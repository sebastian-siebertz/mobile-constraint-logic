module
public import Mobile.Graph

/-! # Projecting a global slide to each lock

Any vertex not belonging to the lock is given its own exterior index.
Thus a slide elsewhere projects either to a port/exterior move or to
an exterior/exterior move. Neither can change the load of this lock.
-/
@[expose] public section
noncomputable section
namespace Mobile.Board.Build
open Interlock Sum
open scoped Classical
variable {W E : Type} (G : Board W E) (A P : ℕ) (hp : 0 < P)
    (ne : ∀ e, G.port e false ≠ G.port e true)

theorem sideInside (e : E) (b : Bool) : InLock G A e (side b) := by
  cases b <;> trivial

theorem side_or_core (e : E) (p : V) (ip : InLock G A e p) :
    (∃ b, p = side b) ∨ ∃ l : Core G A e, p = l.val := by
  by_cases m : interior p = 1
  · exact .inr ⟨⟨p,ip,m⟩,rfl⟩
  left
  cases p <;> try contradiction
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

include ne in
theorem embed_injective (e : E) {p q : V} (ip : InLock G A e p) (iq : InLock G A e q)
    (eq : embed G A P hp e p = embed G A P hp e q) : p = q := by
  rcases side_or_core G A e p ip with ⟨b,rfl⟩|⟨l,rfl⟩ <;>
    rcases side_or_core G A e q iq with ⟨c,rfl⟩|⟨m,rfl⟩ <;>
    simp [portId] at eq
  · cases b <;> cases c <;> first | rfl | exact False.elim (ne e eq) | exact False.elim (ne e eq.symm)
  · rw [eq]

include ne in
theorem edge_embed (e : E) {p q : V} (ip : InLock G A e p) (iq : InLock G A e q)
    (ad : Adj p q) : (graph G A P hp).edge (embed G A P hp e p) (embed G A P hp e q) := by
  refine Link.lock e p q ip iq ad (fun eq => ?_)
  have := embed_injective G A P hp ne e ip iq eq
  subst q
  have ap : Edge p p := ad.elim id id
  rcases arcs ip iq ap with arc|arc <;> exact Nat.lt_irrefl _ arc.1

variable [Fintype W] [Fintype E]

def loc (e : E) (i : Node G A P) : Interlock.V :=
  if h : ∃ p, InLock G A e p ∧ embed G A P hp e p = i then h.choose
  else V.outside ((Fintype.equivFin _ i).val)

include ne in
theorem loc_embed (e : E) (p : V) (ip : InLock G A e p) :
    loc G A P hp e (embed G A P hp e p) = p := by
  unfold loc
  split
  · rename_i h
    exact embed_injective G A P hp ne e h.choose_spec.1 ip h.choose_spec.2
  · rename_i h; exact False.elim (h ⟨p,ip,rfl⟩)

theorem loc_cases (e : E) (i : Node G A P) :
    (InLock G A e (loc G A P hp e i) ∧ embed G A P hp e (loc G A P hp e i) = i) ∨
    loc G A P hp e i = V.outside (Fintype.equivFin _ i).val := by
  unfold loc
  split
  · rename_i h; exact .inl h.choose_spec
  · exact .inr rfl

theorem loc_injective (e : E) : Function.Injective (loc G A P hp e) := by
  intro i j h
  have hl := loc_cases G A P hp e i
  have hr := loc_cases G A P hp e j
  rw [h] at hl
  rcases hl with ⟨ip,eq⟩|eq <;> rcases hr with ⟨iq,eq'⟩|eq'
  · exact eq.symm.trans eq'
  · rw [eq'] at ip; contradiction
  · rw [eq] at iq; contradiction
  · exact (Fintype.equivFin _).injective (Fin.ext (V.outside.inj (eq.symm.trans eq')))

def localState (S : (graph G A P hp).Placement) (e : E) : Interlock.Placement :=
  fun p => if h : ∃ i, loc G A P hp e i = p then S.occ h.choose else 0

@[simp] theorem localState_loc (S : (graph G A P hp).Placement) (e : E) (i : Node G A P) :
    localState G A P hp S e (loc G A P hp e i) = S.occ i := by
  unfold localState
  split
  · rename_i h; rw [loc_injective G A P hp e h.choose_spec]
  · rename_i h; exact False.elim (h ⟨i,rfl⟩)

include ne in
theorem localState_embed (S : (graph G A P hp).Placement) (e : E) (p : V) (ip : InLock G A e p) :
    localState G A P hp S e p = S.occ (embed G A P hp e p) := by
  simpa only [loc_embed G A P hp ne e p ip] using
    localState_loc G A P hp S e (embed G A P hp e p)


theorem localState_bit (S : (graph G A P hp).Placement) (e : E) (p : V) :
    0 ≤ localState G A P hp S e p ∧ localState G A P hp S e p ≤ 1 := by
  unfold localState
  split
  · rename_i h; have := S.bit h.choose; omega
  · omega

theorem localState_in (S : (graph G A P hp).Placement) (e : E) (p : V)
    (occ : localState G A P hp S e p = 1) (ext : ∀ i, p ≠ V.outside i) : InLock G A e p := by
  unfold localState at occ
  split at occ
  · rename_i h
    rcases loc_cases G A P hp e h.choose with r|r
    · exact h.choose_spec ▸ r.1
    · exact False.elim (ext _ (h.choose_spec.symm.trans r))
  · contradiction

include ne in
theorem localState_legal (S : (graph G A P hp).Placement) (e : E) :
    Legal (CapL G A e) (CapR G A e) (localState G A P hp S e) := by
  refine ⟨localState_bit G A P hp S e, ?_, ?_⟩
  · intro l i occ
    exact localState_in G A P hp S e (.site l i) occ (by simp)
  · intro p q edge hq
    have := localState_bit G A P hp S e p
    have := localState_bit G A P hp S e q
    by_contra ht
    have ip : InLock G A e p := localState_in G A P hp S e p (by omega) (by
      intro i eq
      cases edge
      case fan =>
        have no (l : Bank) : ctrl l ≠ V.outside i := by cases l <;> simp [ctrl]
        exact no _ eq
      all_goals grind)
    have iq := localState_in G A P hp S e q (by omega) hq
    have hi := S.indep _ _ (edge_embed G A P hp ne e ip iq (.inl edge))
    rw [localState_embed G A P hp ne S e p ip,localState_embed G A P hp ne S e q iq] at ht
    omega

include ne in
theorem core_neighbor (e : E) {i j : Node G A P} (link : Link G A P hp i j)
    (m : interior (loc G A P hp e i) = 1) :
    Adj (loc G A P hp e i) (loc G A P hp e j) := by
  obtain ⟨l,hl⟩ : ∃ l : Core G A e, i = inr ⟨e,l⟩ := by
    rcases loc_cases G A P hp e i with ⟨ip,eq⟩|r
    · exact ⟨⟨_,ip,m⟩,eq.symm.trans (embed_core G A P hp e ⟨_,ip,m⟩)⟩
    · rw [r] at m; simp [interior] at m
  cases link with
  | path | plain => contradiction
  | lock f p q ip iq ad _ =>
    rcases side_or_core G A f p ip with ⟨b,rfl⟩|⟨u,rfl⟩
    · rw [embed_side] at hl; contradiction
    · have eq : f = e := by
        rw [embed_core] at hl
        exact congrArg Sigma.fst (Sum.inr.inj hl)
      subst f
      rwa [loc_embed G A P hp ne _ _ ip, loc_embed G A P hp ne _ _ iq]

theorem outside_or_port (e : E) (i : Node G A P) (m : interior (loc G A P hp e i) ≠ 1) :
    Interlock.port (loc G A P hp e i) ∨ ∃ l, loc G A P hp e i = V.outside l := by
  cases r : loc G A P hp e i <;> simp [Interlock.port,r,interior] at *

include ne in
theorem projected_edge (e : E) {i j : Node G A P} (link : Link G A P hp i j) :
    Adj (loc G A P hp e i) (loc G A P hp e j) := by
  by_cases mi : interior (loc G A P hp e i) = 1
  · exact core_neighbor G A P hp ne e link mi
  by_cases mj : interior (loc G A P hp e j) = 1
  · exact (core_neighbor G A P hp ne e ((graph G A P hp).symm link) mj).rev
  have diff : loc G A P hp e i ≠ loc G A P hp e j :=
    fun eq => (graph G A P hp).loopless i ((loc_injective G A P hp e eq).symm ▸ link)
  rcases outside_or_port G A P hp e i mi with a|⟨l,h⟩ <;>
    rcases outside_or_port G A P hp e j mj with b|⟨k,g⟩
  · rcases a with a|a <;> rcases b with b|b <;> rw [a,b] at diff ⊢
    · contradiction
    · exact .inl .xy
    · exact .inr .xy
    · contradiction
  · rw [g]; exact .inl (.ext _ _ a)
  · rw [h]; exact .inr (.ext _ _ b)
  · rw [h,g]; exact .inl (.other _ _)


include ne in
theorem project (S T : (graph G A P hp).Placement) (i j : Node G A P)
    (m : (graph G A P hp).Along S T i j) (e : E) :
    Interlock.Slide (CapL G A e) (CapR G A e) (localState G A P hp S e)
      (localState G A P hp T e) (loc G A P hp e i) (loc G A P hp e j) := by
  have neq : i ≠ j := by intro eq; subst j; exact (graph G A P hp).loopless i m.1
  refine ⟨localState_legal G A P hp ne S e, localState_legal G A P hp ne T e,
    projected_edge G A P hp ne e m.1, ?_, ?_, ?_⟩
  · have := m.2 i
    simp [neq] at this
    rw [localState_loc]; have := S.bit i; omega
  · have := m.2 j
    simp [Ne.symm neq] at this
    rw [localState_loc]; have := T.bit j; omega
  · intro p
    by_cases h : ∃ k, loc G A P hp e k = p
    · obtain ⟨k,rfl⟩ := h
      simp only [localState_loc,(loc_injective G A P hp e).eq_iff]
      have h := m.2 k
      split <;> split <;> grind
    · have hq : p ≠ loc G A P hp e j := fun r => h ⟨j,r.symm⟩
      have hp' : p ≠ loc G A P hp e i := fun r => h ⟨i,r.symm⟩
      simp [localState,h,hq,hp']

def ok (S : (graph G A P hp).Placement) :=
  ∀ e, Safe (CapL G A e) (CapR G A e) (localState G A P hp S e)

include ne in
theorem invariant (S T : (graph G A P hp).Placement) (hs : ok G A P hp S)
    (r : (graph G A P hp).Move S T) : ok G A P hp T := by
  obtain ⟨i,j,m⟩ := r
  intro e ht
  have z := project G A P hp ne S T i j m e
  exact (arbitrarySlides (.step .start z) z.src (hs e) ht).2

def bin : Node G A P → W ⊕ E
  | inl (w,_) => inl w
  | inr ⟨e,_⟩ => inr e

omit [Fintype W] [Fintype E] in
theorem portEdges (i j : Node G A P) (w z : W) (m : (graph G A P hp).edge i j)
    (bi : bin G A P i = inl w) (bj : bin G A P j = inl z) (n : w ≠ z) :
    i = portId G A P hp w ∧ j = portId G A P hp z ∧
      (G.adj w z ∨ ∃ e b, G.port e b = w ∧ G.port e (!b) = z) := by
  change Link G A P hp i j at m
  cases m with
  | path _ _ _ _ => simp [bin] at bi bj; exact False.elim (n (bi.symm.trans bj))
  | plain _ _ _ a =>
    simp [portId,bin] at bi bj
    exact ⟨by rw [bi],by rw [bj],.inl (bi ▸ bj ▸ a)⟩
  | lock e p q ip iq _ _ =>
    rcases side_or_core G A e p ip with ⟨d,rfl⟩|⟨l,rfl⟩ <;>
      rcases side_or_core G A e q iq with ⟨k,rfl⟩|⟨r,rfl⟩ <;>
      simp [portId,bin] at bi bj ⊢
    have diff : k = !d := by cases d <;> cases k <;> grind
    exact ⟨bi,bj,.inr ⟨e,by cases d <;> grind⟩⟩

def view (S : (graph G A P hp).Placement) : Frame W E where
  h e := decide (head (CapL G A e) (CapR G A e) (localState G A P hp S e) = V.y)
  free
    | inl w => P - ∑ i : Fin (2*P), S.occ (inl (w,i))
    | inr e => ((A : Int) + G.peak e - G.amount A e (localState G A P hp S e)).toNat

theorem headEq (S : (graph G A P hp).Placement) (e : E) :
    head (CapL G A e) (CapR G A e) (localState G A P hp S e) =
      side ((view G A P hp S).h e) := by
  simp only [view,head,side]
  split <;> simp

theorem loadEq (S : (graph G A P hp).Placement) (hs : ok G A P hp S) (e : E) :
    G.amount A e (localState G A P hp S e) + ((view G A P hp S).free (inr e) : Int) =
      (A : Int) + G.peak e := by
  have bd := hs e
  unfold Safe CapL CapR at bd
  simp only [view, amount]
  unfold peak capacity at *
  split at bd <;> omega


open Finset

theorem cast_sum {I : Type} (s : Finset I) (f : I → ℕ) :
    ((∑ i ∈ s, f i : ℕ) : ℤ) = ∑ i ∈ s, (f i : ℤ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => simp [sum_insert hx,ih]

omit [Fintype W] [Fintype E] in
theorem private_bound (S : (graph G A P hp).Placement) (w : W) :
    ∑ i : Fin (2*P), S.occ (inl (w,i)) ≤ P := by
  let f (i : ℕ) := if h : i < 2*P then S.occ (inl (w,⟨i,h⟩)) else 0
  have aux (n : ℕ) (hn : n ≤ P) : ∑ i ∈ range (2*n), f i ≤ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hi : 2*n < 2*P := by omega
      have hj : 2*n+1 < 2*P := by omega
      have ed : (graph G A P hp).edge (inl (w,⟨2*n,hi⟩)) (inl (w,⟨2*n+1,hj⟩)) :=
        Link.path _ _ _ (.inl rfl)
      have bound : f (2*n) + f (2*n+1) ≤ 1 := by simpa [f, hi,hj] using S.indep _ _ ed
      rw [show 2*(n+1)=2*n+1+1 by omega, sum_range_succ,sum_range_succ]
      have := ih (by omega)
      omega
  rw [sum_fin_eq_sum_range]
  exact aux P (by omega)

theorem private_sum (S : (graph G A P hp).Placement) (w : W) :
    ∑ i : Fin (2*P), S.occ (inl (w,i)) =
      ∑ i ∈ univ.filter (fun i => bin G A P i = inl w), S.occ i := by
  refine sum_bij (fun i _ => inl (w,i)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _; exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  · simp
  · intro k h
    have eq := (mem_filter.mp h).2
    rcases k with ⟨l,i⟩|⟨e,p⟩ <;> simp [bin] at eq
    subst l; exact ⟨i,mem_univ _,rfl⟩

theorem lock_sum (S : (graph G A P hp).Placement) (e : E) :
    ∑ l : Core G A e, S.occ (inr ⟨e,l⟩) =
      ∑ i ∈ univ.filter (fun i => bin G A P i = inr e), S.occ i := by
  refine sum_bij (fun l _ => inr ⟨e,l⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _; exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  · simp
  · intro k h
    have eq := (mem_filter.mp h).2
    rcases k with ⟨l,i⟩|⟨f,p⟩ <;> simp [bin] at eq
    subst f; exact ⟨p,mem_univ _,rfl⟩

abbrev CoreIndex (e : E) := Unit ⊕ Unit ⊕ Unit ⊕ Fin (6*CapR G A e) ⊕
    Fin (6*CapL G A e) ⊕ Fin (6*CapL G A e)

def enumerate (e : E) : CoreIndex G A e → Core G A e
  | inl _ => ⟨.h,trivial,rfl⟩
  | inr (inl _) => ⟨.u,trivial,rfl⟩
  | inr (inr (inl _)) => ⟨.v,trivial,rfl⟩
  | inr (inr (inr (inl i))) => ⟨.site .X i.val,i.isLt,rfl⟩
  | inr (inr (inr (inr (inl i)))) => ⟨.site .B i.val,i.isLt,rfl⟩
  | inr (inr (inr (inr (inr i)))) => ⟨.site .Y i.val,i.isLt,rfl⟩

omit [Fintype W] [Fintype E] in
theorem enumerate_bij (e : E) : Function.Bijective (enumerate G A e) := by
  constructor
  · rintro (p|p|p|p|p|p) (q|q|q|q|q|q) eq <;> simp [enumerate,Fin.ext_iff] at eq ⊢
    all_goals assumption
  · rintro ⟨p,ip,m⟩
    cases p with
    | h => exact ⟨inl (),rfl⟩
    | u => exact ⟨inr (inl ()),rfl⟩
    | v => exact ⟨inr (inr (inl ())),rfl⟩
    | site l i =>
      cases l
      · exact ⟨inr (inr (inr (inl ⟨i,ip⟩))),rfl⟩
      · exact ⟨inr (inr (inr (inr (inl ⟨i,ip⟩)))),rfl⟩
      · exact ⟨inr (inr (inr (inr (inr ⟨i,ip⟩)))),rfl⟩
    | _ => simp [interior] at m


theorem sum_count (s : Interlock.Placement) (l : Bank) (n : ℕ) :
    ∑ i : Fin n, s (.site l i.val) = count s l n := by
  rw [Fin.sum_univ_eq_sum_range (fun i => s (.site l i))]
  induction n with
  | zero => simp [count]
  | succ n ih => rw [sum_range_succ,ih,count]

omit [Fintype W] [Fintype E] in
theorem core_count (s : Interlock.Placement) (e : E) :
    ∑ l : Core G A e, s l.val =
      s .h + (s .u + (s .v + (count s .X (6*CapR G A e) +
        (count s .B (6*CapL G A e) + count s .Y (6*CapL G A e))))) := by
  let m := Equiv.ofBijective (enumerate G A e) (enumerate_bij G A e)
  rw [← Fintype.sum_equiv m (fun i => s (enumerate G A e i).val) _ (fun _ => rfl)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, enumerate, sum_count]

def cap : W ⊕ E → ℕ
  | inl _ => P
  | inr e => 5 * CapL G A e + 2 * CapR G A e + 1 + A + G.peak e

include ne in
theorem balance (S : (graph G A P hp).Placement) (good : ok G A P hp S) (k : W ⊕ E) :
    (view G A P hp S).free k + ∑ i ∈ univ.filter (fun i => bin G A P i = k), S.occ i =
      cap G A P k := by
  cases k with
  | inl w =>
    rw [← private_sum]
    exact Nat.sub_add_cancel (private_bound G A P hp S w)
  | inr e =>
    rw [← lock_sum]
    have eq : ((∑ l : Core G A e, S.occ (inr ⟨e,l⟩) : ℕ) : ℤ) =
        ∑ l : Core G A e, localState G A P hp S e l.val := by
      rw [cast_sum]
      apply sum_congr rfl
      intro l _
      rw [localState_embed G A P hp ne _ _ _ l.property.1,embed_core]
    rw [core_count] at eq
    have := loadEq G A P hp S good e
    unfold amount load excess at this
    simp only [len] at this
    simp only [cap,CapL,CapR] at eq ⊢
    omega

def assembly (ne : ∀ e, G.port e false ≠ G.port e true) :
    G.Assembly (graph G A P hp) A where
  bin := bin G A P
  cap := cap G A P
  view := view G A P hp
  ok := ok G A P hp
  balance := balance G A P hp ne
  portId := portId G A P hp
  loc := loc G A P hp
  localState := localState G A P hp
  portLoc := fun e b => by
    rw [← embed_side G A P hp e b,loc_embed G A P hp ne e _ (sideInside G A e b)]
  identify := fun e i b eq => by
    apply loc_injective G A P hp e
    rw [eq,← embed_side G A P hp e b,loc_embed G A P hp ne e _ (sideInside G A e b)]
  portBin := fun _ => rfl
  portEdges := portEdges G A P hp
  invariant := invariant G A P hp ne
  project := fun S T i j _ => project G A P hp ne S T i j
  loadEq := loadEq G A P hp
  headEq := fun S _ => headEq G A P hp S

end Mobile.Board.Build
