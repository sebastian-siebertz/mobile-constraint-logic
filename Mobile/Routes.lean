module
public import Mobile.Path
public import Mobile.Interlock

@[expose] public section
/-! # Concrete redistribution routes in the interlock. -/
namespace Mobile.Interlock

open Bank V Path

def Adj (p q : V) := Edge p q ∨ Edge q p

theorem Adj.rev {p q} (e : Adj p q) : Adj q p := Or.symm e

def up (r : Bank) (i n : Nat) := (List.range' i n).map (site r)

def down (r : Bank) (n : Nat) := (up r 0 n).reverse

theorem up_succ (r i n) : up r i (n+1) = site r i :: up r (i+1) n := by
  simp [up,List.range'_succ]

theorem down_succ (r n) : down r (n+1) = site r n :: down r n := by
  simp [down,up,List.range'_concat]

theorem up_mem {r i n p} : p ∈ up r i n ↔ ∃ j, (i ≤ j ∧ j < i+n) ∧ site r j = p := by
  simp [up,List.mem_range']
  constructor
  · rintro ⟨j,⟨k,hk,hj⟩,rfl⟩; exact ⟨j,by omega,rfl⟩
  · rintro ⟨j,hj,rfl⟩; exact ⟨j,⟨j-i,by omega,by omega⟩,rfl⟩

theorem down_mem {r n p} : p ∈ down r n ↔ ∃ j, j < n ∧ site r j = p := by
  simp [down,up_mem]

theorem neighbors {r i p} (e : Adj p (site r i)) :
    p = ctrl r ∧ i % 3 ≠ 1 ∨
    (∃ j, p = site r j ∧ (i+1=j ∨ j+1=i)) ∨
    (i=0 ∧ (r = X ∧ p=h ∨ r = B ∧ p=v ∨ r=Y ∧ p=u)) := by
  rcases e with e|e
  · cases e <;> grind
  · generalize eq : site r i = z at e
    cases e
    case fan l _ _ => cases l <;> simp [ctrl] at eq
    all_goals grind [port]

theorem separate {r i p} (hne : site r i ≠ p) (e : ¬Adj p (site r i)) :
    Apart Adj (site r i) p := ⟨hne, fun f => e f.rev,e⟩

theorem ascending (r i n) : Induced Adj (up r i n) := by
  induction n generalizing i with
  | zero => exact .nil
  | succ n ih =>
    rw [up_succ]
    cases n with
    | zero => exact .one _
    | succ k =>
      have t := ih (i+1)
      rw [up_succ] at t ⊢
      refine .cons (by simp) (.inl (.line _ _)) (.inr (.line _ _)) ?_ t
      intro z hz
      obtain ⟨j,hj,rfl⟩ := up_mem.mp hz
      refine separate (by simp; omega) (fun e => ?_)
      have := neighbors e
      cases r <;> grind [ctrl]

theorem spine (n : Nat) : Induced Adj (u :: up Y 0 n) := by
  cases n with
  | zero => exact .one _
  | succ n =>
    have t := ascending Y 0 (n+1)
    rw [up_succ] at t ⊢
    refine .cons (by simp) (.inl .uy) (.inr .uy) ?_ t
    intro z hz
    obtain ⟨j,hj,rfl⟩ := up_mem.mp hz
    have e : ¬Adj u (site Y j) := by intro f; have := neighbors f; grind [ctrl]
    exact ⟨by simp,e,fun f => e f.rev⟩

inductive Branch | W | Z
open Branch

def bank : Branch → Bank | W => B | Z => X
def mid : Branch → V | W => v | Z => h

def route (d : Branch) (n m : Nat) :=
  down (bank d) n ++ mid d :: u :: up Y 0 m

theorem route_induced (d n m) : Induced Adj (route d n m) := by
  unfold route
  induction n with
  | zero =>
    have e : Adj (mid d) u := by cases d; exact .inr .uv; exact .inl .hu
    refine .cons (by cases d <;> simp [mid]) e e.rev ?_ (spine m)
    intro z hz
    obtain ⟨j,_,rfl⟩ := up_mem.mp hz
    have f : ¬Adj (mid d) (site Y j) := by intro g; have := neighbors g; cases d <;> grind [ctrl,mid]
    exact ⟨by cases d <;> simp [mid],f,fun g => f g.rev⟩
  | succ n ih =>
    rw [down_succ,List.cons_append]
    cases n with
    | zero =>
      have e : Adj (site (bank d) 0) (mid d) := by cases d; exact .inr .vb; exact .inr .hx
      refine .cons (by cases d <;> simp [bank,mid]) e e.rev ?_ ih
      intro z hz
      simp only [List.mem_cons,up_mem] at hz
      apply separate
      · cases d <;> grind [bank]
      · intro f; have := neighbors f; cases d <;> grind [ctrl,bank]
    | succ k =>
      rw [down_succ,List.cons_append] at ih ⊢
      refine .cons (by simp) (.inr (.line _ _)) (.inl (.line _ _)) ?_ ih
      intro z hz
      simp only [List.mem_append,List.mem_cons,up_mem,down_mem] at hz
      apply separate
      · cases d <;> grind [mid,bank]
      · intro f; have := neighbors f; cases d <;> grind [mid,ctrl,bank]


def tunnel (a b : Nat) (d : Branch) := route d (6 * len a b (bank d)) (6*a)
def Ready (d : Branch) (c : Plan) : Prop :=
  match d with
  | W => OnW c
  | Z => c.token = some u ∧ c.eb = 0

def frozen : Branch → Bank | W => X | Z => B

variable {a b : Nat} {d : Branch} {c f : Plan} {s : Placement} {ps : List V}

theorem mem_tunnel (p : V) :
    p ∈ tunnel a b d ↔
      (∃ i, i < 6*len a b (bank d) ∧ site (bank d) i = p) ∨
      p = mid d ∨ p = u ∨ (∃ i, i < 6*a ∧ site Y i = p) := by
  simp [tunnel,route,up_mem,down_mem]

theorem fixed_bank (hc : Ready d c) (hf : Ready d f)
    (same : c.e (frozen d) = f.e (frozen d))
    {p : V} (hp : p ∉ tunnel a b d) : place a b c p = place a b f p := by
  rw [mem_tunnel] at hp
  cases p with
  | site l i =>
    cases l <;> cases d <;> simp [place,bank,frozen,Plan.e,len] at *
    all_goals first | rw [same] | (unfold pattern; split; rfl; omega)
  | _ => cases d <;> simp [mid,Ready,OnW,place] at * <;> grind

theorem frozen_only (hc : Ready d c) (ok : c.ok a b)
    {p : V} (hp : p ∉ tunnel a b d) (occ : place a b c p = 1) :
    ∃ i, p = site (frozen d) i := by
  rw [mem_tunnel] at hp
  cases p with
  | site l i =>
    have := ok.legal.bound l i occ
    cases l <;> cases d <;> simp [bank,frozen,len] at * <;> omega
  | _ => cases d <;> simp [mid,Ready,OnW,place] at * <;> grind

theorem tunnel_free (hc : Ready d c) (ok : c.ok a b)
    {p q : V} (hp : p ∈ tunnel a b d) (hq : q ∉ tunnel a b d)
    (e : Adj p q) : place a b c q = 0 := by
  have := ok.legal.bit q
  suffices place a b c q ≠ 1 by omega
  intro occ
  obtain ⟨i,rfl⟩ := frozen_only hc ok hq occ
  have he := neighbors e
  rw [mem_tunnel] at hp
  cases d
  · grind [bank,mid,frozen,ctrl]
  · have hid : i % 3 ≠ 1 := by grind [bank,mid,frozen,ctrl]
    have eb : c.eb = 0 := hc.2
    simp [place,Plan.e,frozen,eb,usual _ _ hid] at occ

def read (s : Placement) (ps : List V) := ps.map (fun p => decide (s p = 1))

theorem read_length (s ps) : ps.length = (read s ps).length := by simp [read]

theorem read_count (ls : Legal a b s) (r : Bank) (n : Nat) :
    ((read s (down r n)).count true : Int) = count s r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [down_succ,count,← ih]
    have := ls.bit (site r n)
    by_cases h : s (site r n) = 1
    · simp [read,h]
    · have h0 : s (site r n) = 0 := by omega
      simp [read,h0]

theorem read_total (hc : Ready d c) (ok : c.ok a b) :
    ((read (place a b c) (tunnel a b d)).count true : Int) =
      load a b (place a b c) + 5*a + 2*b + 1 -
      count (place a b c) (frozen d) (6 * len a b (frozen d)) := by
  let s := place a b c
  have right : ((read s (up Y 0 (6*a))).count true : Int) = count s Y (6*a) := by
    simpa [down,read] using read_count ok.legal Y (6*a)
  have aux (p : V) (l : List V) :
      ((read s (p :: l)).count true : Int) = s p + (read s l).count true := by
    have := ok.legal.bit p
    have : s p = 0 ∨ s p = 1 := by unfold s; omega
    rcases this with e|e <;> simp [read,e] <;> omega
  change ((read s _).count true : Int) = _
  unfold tunnel route
  rw [show ∀ l r, read s (l ++ r) = read s l ++ read s r by simp [read],
      List.count_append,Int.natCast_add,aux,aux,right,read_count ok.legal]
  unfold s load excess
  cases d <;> simp [frozen,bank,len,mid,Ready,OnW] at *
  all_goals simp only [place] at *; grind


def picked (s : Placement) (ps : List V) := tokens ps (read s ps)

theorem picked_eq (s ps) : picked s ps = ps.filter (fun p => decide (s p = 1)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold picked read at *
    by_cases h : s p = 1 <;> simp [h,tokens,ih]

theorem distinct (ind : Induced Adj ps) : ps.Nodup := by
  induction ind with
  | nil => simp
  | one => simp
  | cons ne _ _ free _ ih =>
    exact List.nodup_cons.mpr ⟨by simp; exact ⟨ne,fun h => (free _ h).1 rfl⟩,ih⟩

theorem legal_picked (ls : Legal a b s) (d : Branch) :
    Independent Adj (picked s (tunnel a b d)) := by
  rw [picked_eq]
  have ok : ∀ p ∈ (tunnel a b d).filter (fun z => decide (s z = 1)), s p = 1 ∧ ∀ i, p ≠ outside i := by
    intro p hp
    simp [mem_tunnel] at hp
    exact ⟨hp.2,by cases d <;> grind [mid]⟩
  have nd := (distinct (show Induced Adj (tunnel a b d) from route_induced ..)).filter
    (fun z => decide (s z = 1))
  refine List.Pairwise.imp_of_mem ?_ nd
  intro p q hp hq ne
  obtain ⟨op,ip⟩ := ok p hp
  obtain ⟨oq,iq⟩ := ok q hq
  have no : ¬ Adj p q := by
    rintro (e|e)
    · have := ls.indep e iq; omega
    · have := ls.indep e ip; omega
  exact ⟨ne,no,fun a => no a.rev⟩

theorem tunnel_moves (hc : Ready d c) (hf : Ready d f) (ok : c.ok a b) (good : f.ok a b)
    (same : c.e (frozen d) = f.e (frozen d))
    (bal : load a b (place a b c) = load a b (place a b f)) :
    Slides Adj (tunnel a b d) [] (picked (place a b c) (tunnel a b d))
      (picked (place a b f) (tunnel a b d)) := by
  refine induced_path (route_induced ..) (read_length ..) (read_length ..)
    (by rw [List.append_nil]; exact legal_picked ok.legal d)
    (by rw [List.append_nil]; exact legal_picked good.legal d) (by simp) ?_
  rw [tokens_count (read_length ..),tokens_count (read_length ..)]
  have he := ok.excess_eq (frozen d)
  have he' := good.excess_eq (frozen d)
  unfold excess at he he'
  have := read_total hc ok
  have := read_total hf good
  omega


def patch (ps : List V) (s : Placement) (xs : List V) (p : V) : Int :=
  if p ∈ ps then xs.count p else s p

variable {xs ys : List V}

theorem unit (nd : xs.Nodup) {p : V} :
    (xs.count p : Int) = if p ∈ xs then 1 else 0 := by
  split
  · rename_i h
    have aux (l : List V) (nd : l.Nodup) (h : p ∈ l) : l.count p = 1 := by
      induction l with
      | nil => simp at h
      | cons q qs ih =>
        obtain ⟨ne,dn⟩ := List.nodup_cons.mp nd
        rcases List.mem_cons.mp h with rfl|e
        · simp [List.count_eq_zero_of_not_mem ne]
        · have eq : q ≠ p := by grind
          simp [ih dn e,eq]
    simp [aux xs nd h]
  · rename_i h; simp [List.count_eq_zero_of_not_mem h]

theorem patch_eq (ls : Legal a b s) (nd : ps.Nodup) :
    patch ps s (picked s ps) = s := by
  rw [picked_eq]; funext p
  have := ls.bit p
  unfold patch
  rw [unit (nd.filter _)]
  simp; split <;> grind

theorem patch_legal (hc : Ready d c) (ok : c.ok a b)
    (ind : Independent Adj xs) :
    Legal a b (patch (tunnel a b d) (place a b c) xs) := by
  let ps := tunnel a b d
  let s := place a b c
  have nd : xs.Nodup := List.Pairwise.imp (fun h => h.1) ind
  have bit (p : V) : 0 ≤ patch ps s xs p ∧ patch ps s xs p ≤ 1 := by
    have := ok.legal.bit p
    unfold patch s; rw [unit nd]; grind
  refine ⟨bit, ?_, ?_⟩
  · intro l i occ
    unfold patch at occ
    split at occ
    · rename_i m; rw [mem_tunnel] at m
      cases d <;> cases l <;> simp [bank,mid,len] at * <;> omega
    · exact ok.legal.bound l i occ
  · intro p q e free
    have := bit p
    have := bit q
    unfold patch ps s at *
    rw [unit nd,unit nd]
    by_cases hp : p ∈ tunnel a b d <;> by_cases hq : q ∈ tunnel a b d
    · have dd : p ≠ q := by
        intro eq
        cases e
        case fan => have no (l : Bank) (i : Nat) : ctrl l ≠ site l i := by cases l <;> simp [ctrl]
                    exact no _ _ eq
        all_goals grind [port]
      have ex : ¬ (p ∈ xs ∧ q ∈ xs) := by
        rintro ⟨op,oq⟩
        have pair := List.pairwise_iff_getElem.mp ind
        obtain ⟨i,rfl⟩ := List.mem_iff_get.mp op
        obtain ⟨j,rfl⟩ := List.mem_iff_get.mp oq
        rcases Nat.lt_trichotomy i.val j.val with l|l|l
        · exact (pair i.val j.val i.isLt j.isLt l).2.1 (.inl e)
        · exact dd (congrArg _ (Fin.ext l))
        · exact (pair j.val i.val j.isLt i.isLt l).2.2 (.inl e)
      grind
    · rw [ite_eq_right hq,tunnel_free hc ok hp hq (.inl e)]; grind
    · rw [ite_eq_right hp,tunnel_free hc ok hq hp (.inr e)]; grind
    · rw [ite_eq_right hp,ite_eq_right hq]; exact ok.legal.indep e free


theorem swap_delta (m : Swap Adj ps xs ys) (s : Placement) :
    ∃ p q, Adj p q ∧ p ∈ ps ∧ q ∈ ps ∧ p ∈ xs ∧ q ∈ ys ∧
      ∀ z, patch ps s ys z - patch ps s xs z =
        (if z = q then 1 else 0) - (if z = p then 1 else 0) := by
  induction m with
  | @first p q l hp hq e =>
    refine ⟨p,q,e,hp,hq,by simp,by simp,fun z => ?_⟩
    simp [patch,List.count_cons]
    grind
  | @cons headSite l k _ ih =>
    obtain ⟨p,q,e,hp,hq,i,j,f⟩ := ih
    refine ⟨p,q,e,hp,hq,by simp [i],by simp [j],fun z => ?_⟩
    have := f z
    simp [patch,List.count_cons] at *
    grind

theorem lift_moves (hc : Ready d c) (ok : c.ok a b)
    (w : Slides Adj (tunnel a b d) [] xs ys) :
    Independent Adj ys ∧
    Walk a b (patch (tunnel a b d) (place a b c) xs) (patch (tunnel a b d) (place a b c) ys) := by
  induction w with
  | start hi => rw [List.append_nil] at hi; exact ⟨hi,.start⟩
  | step _ m hi ih =>
    simp only [List.append_nil] at hi m
    obtain ⟨p,q,e,hp,hq,i,j,f⟩ := swap_delta m (place a b c)
    have nd : ∀ {l : List V}, Independent Adj l → l.Nodup :=
      fun h => List.Pairwise.imp (fun a => a.1) h
    exact ⟨hi, ih.2.step (p := p) (q := q)
      ⟨patch_legal hc ok ih.1,patch_legal hc ok hi,e,
        by simp [patch,hp,unit (nd ih.1),i],by simp [patch,hq,unit (nd hi),j],f⟩⟩

/-- Each W or Z operation of the schedule expands into actual token slides. -/
theorem redistribute (hc : Ready d c) (hf : Ready d f) (ok : c.ok a b) (good : f.ok a b)
    (same : c.e (frozen d) = f.e (frozen d))
    (bal : load a b (place a b c) = load a b (place a b f)) :
    Walk a b (place a b c) (place a b f) := by
  have move := (lift_moves hc ok (tunnel_moves hc hf ok good same bal)).2
  have nd := distinct (show Induced Adj (tunnel a b d) from route_induced ..)
  have update (xs : List V) :
      patch (tunnel a b d) (place a b c) xs = patch (tunnel a b d) (place a b f) xs := by
    funext p
    unfold patch
    split
    · rfl
    · exact fixed_bank hc hf same (by assumption)
  rw [patch_eq ok.legal nd, update, patch_eq good.legal nd] at move
  exact move

end Mobile.Interlock
