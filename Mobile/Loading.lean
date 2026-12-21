module
public import Mobile.Routes

@[expose] public section
/-!
# Realizing the interlock loading schedule

The port belongs to the interlock. We represent the remaining 2P−1 vertices
of its private path by a bit list. Loading and unloading change no other
vertices and never use the other port. A surrounding graph may therefore
supply any fixed independent exterior with no occupied neighbor of the
supplying port or the private path.
-/
namespace Mobile.Interlock

open V Path Branch

/-- The suffix after the port. -/
def tail (P k : Nat) : Bits := (standard P k).tail

variable {P k a b : Nat} {s t : Placement} {α β : Bits} {p q z : V}

theorem tail_spec (hk : k ≤ P) (hP : 0 < P) :
    standard P k = false :: tail P k ∧ (tail P k).length + 1 = 2*P ∧
    (tail P k).count true = P-k ∧ Valid (tail P k) := by
  obtain ⟨hl,hn,hv,hf⟩ := standard_spec P k hk
  unfold tail
  generalize he : standard P k = bits at *
  cases bits with
  | nil => simp at hl; omega
  | cons c cs =>
    cases c
    · simp [Valid] at *; exact ⟨hl,hn,hv⟩
    · simp at hf

theorem next_tail (hk : k < P) :
    tail P (k+1) = false :: standard (P-1) k := by
  unfold tail standard
  rw [show 2*(k+1) = 2*k+1+1 by omega, List.replicate_succ,List.replicate_succ,
      show P-(k+1) = P-1-k by omega]
  rfl

/-- Bring the first available token to position 1, leaving the remaining
tokens already in their target standard placement. -/
theorem prepare (hk : k < P) :
    Steps (tail P k) (true :: standard (P-1) k) := by
  obtain ⟨_,hl,hn,hv⟩ := tail_spec (Nat.le_of_lt hk) (by omega)
  obtain ⟨hl',hn',hv',hf'⟩ := standard_spec (P-1) k (by omega)
  refine rearrange hv ⟨hf',hv'⟩ ?_ ?_
  · simp [hl']; omega
  · simp [hn']; omega

/-- These conditions cover independence on every edge, including the edge
from the supplying port to the first bit of the path suffix. -/
structure Local (a b P : Nat) (z : V) (s : Placement) (α : Bits) : Prop where
  interlock : Legal a b s
  exterior : ∀ i, s (outside i) = 0
  unused : s (opposite z) = 0
  bits : Valid α
  size : α.length + 1 = 2*P
  join : s z = 0 ∨ α.head? ≠ some true

/-- The three types of individual loading steps: a slide confined to the
interlock, a slide confined to the path suffix, or a slide across their seam. -/
inductive LocalMove (a b : Nat) (z : V) : Placement → Bits → Placement → Bits → Prop
  | interior {s t : Placement} {α : Bits} {p q : V} :
      Slide a b s t p q → LocalMove a b z s α t α
  | shift {s : Placement} {α β : Bits} :
      Shift α β → LocalMove a b z s α s β
  | supply {s t : Placement} {α : Bits} :
      port z → s z = 0 → (∀ p, t p = s p + if p = z then 1 else 0) →
      LocalMove a b z s (true :: α) t (false :: α)

/-- Walk on local independent sets; either direction of a slide is allowed. -/
inductive Execute (a b P : Nat) (z : V) (s : Placement) (α : Bits) : Placement → Bits → Prop
  | start : Local a b P z s α → Execute a b P z s α s α
  | step {r t : Placement} {β γ : Bits} : Execute a b P z s α r β →
      (LocalMove a b z r β t γ ∨ LocalMove a b z t γ r β) →
      Local a b P z t γ → Execute a b P z s α t γ

theorem Execute.endState (w : Execute a b P z s α t β) : Local a b P z t β := by
  cases w <;> assumption

theorem Execute.trans {u : Placement} {γ : Bits} (w : Execute a b P z s α t β)
    (w' : Execute a b P z t β u γ) : Execute a b P z s α u γ := by
  induction w' with
  | start => exact w
  | step _ m l ih => exact ih.step m l

theorem Execute.reverse (w : Execute a b P z s α t β) : Execute a b P z t β s α := by
  induction w with
  | start l => exact .start l
  | step w m l ih => exact (Execute.step (.start l) m.symm w.endState).trans ih

theorem Execute.repack {r : Placement} {γ : Bits} (w : Execute a b P z r γ s α)
    (empty : s z = 0) (m : Steps α β) : Execute a b P z r γ s β := by
  induction m with
  | refl => exact w
  | snoc _ shift valid ih =>
    let e := ih.endState
    exact ih.step (.inl (.shift shift))
      ⟨e.interlock,e.exterior,e.unused,valid,by rw [← shift.length]; exact e.size,.inl empty⟩


theorem Execute.supply {r : Placement} {γ : Bits} (w : Execute a b P z r γ s (tail P k))
    (hz : port z) (hk : k < P) (empty : s z = 0) (good : Legal a b t)
    (delta : ∀ p, t p = s p + if p = z then 1 else 0) :
    Execute a b P z r γ t (tail P (k+1)) := by
  have ready := w.repack empty (prepare hk)
  rw [next_tail hk]
  refine ready.step (.inl (.supply hz empty delta)) ⟨good,?_,?_,?_,?_,.inr (by simp)⟩
  · intro i
    rw [delta,w.endState.exterior]
    rcases hz with rfl|rfl <;> simp
  · rw [delta,w.endState.unused]
    rcases hz with rfl|rfl <;> simp [opposite]
  · exact (standard_spec (P-1) k (by omega)).2.2.1
  · exact ready.endState.size

theorem Execute.internal {r : Placement} {γ : Bits} (w : Execute a b P z r γ s α)
    (m : Slide a b s t p q) (hz : port z)
    (dest : interior q = 1) : Execute a b P z r γ t α := by
  have not_q (i) : outside i ≠ q := by intro e; subst q; simp [interior] at dest
  have keep (i : V) (ne : i ≠ q) : t i ≤ s i := by
    have := m.delta i
    rw [ite_eq_right ne] at this
    split at this <;> omega
  have e := w.endState
  refine w.step (.inl (.interior m)) ⟨m.dst,?_,?_,e.bits,e.size,?_⟩
  · intro i
    have := keep (outside i) (not_q i)
    have := e.exterior i
    have := m.dst.bit (outside i)
    omega
  · have ne : opposite z ≠ q := by
      intro eq; subst q; rcases hz with rfl|rfl <;> simp [opposite,interior] at dest
    have := keep (opposite z) ne
    have := e.unused
    have := m.dst.bit (opposite z)
    omega
  · rcases e.join with h0|hf
    · left
      have ne : z ≠ q := by
        intro eq; subst q; rcases hz with rfl|rfl <;> contradiction
      have := keep z ne
      have := m.dst.bit z
      omega
    · exact .inr hf

theorem route_interior {d : Branch} (hp : p ∈ tunnel a b d) :
    interior p = 1 := by
  rw [mem_tunnel] at hp
  rcases hp with ⟨i,_,rfl⟩|rfl|rfl|⟨i,_,rfl⟩
  all_goals cases d <;> rfl


variable {c f : Plan} {d : Branch}

/-- Lifting the path proof while keeping every bit of the private suffix
fixed. The destination of every such slide is internal. -/
theorem executeRoute {xs ys : List V} (hz : port z) (hc : Ready d c) (ok : c.ok a b)
    (w : Slides Adj (tunnel a b d) [] xs ys)
    (ls : Local a b P z (patch (tunnel a b d) (place a b c) xs) α) :
    Independent Adj ys ∧
    Execute a b P z (patch (tunnel a b d) (place a b c) xs) α
      (patch (tunnel a b d) (place a b c) ys) α := by
  induction w with
  | start hi => rw [List.append_nil] at hi; exact ⟨hi,.start ls⟩
  | step _ m hi ih =>
    simp only [List.append_nil] at hi m
    obtain ⟨p,q,e,hp,hq,i,j,f⟩ := swap_delta m (place a b c)
    have nd : ∀ {l : List V}, Independent Adj l → l.Nodup :=
      fun h => List.Pairwise.imp (fun a => a.1) h
    exact ⟨hi, ih.2.internal (p := p) (q := q)
      ⟨patch_legal hc ok ih.1,patch_legal hc ok hi,e,
        by simp [patch,hp,unit (nd ih.1),i],by simp [patch,hq,unit (nd hi),j],f⟩ hz
      (route_interior hq)⟩

theorem Execute.route {r : Placement} {γ : Bits} (w : Execute a b P z r γ (place a b c) α)
    (hz : port z) (hc : Ready d c) (hf : Ready d f) (ok : c.ok a b) (good : f.ok a b)
    (same : c.e (frozen d) = f.e (frozen d))
    (bal : load a b (place a b c) = load a b (place a b f)) :
    Execute a b P z r γ (place a b f) α := by
  have nd := distinct (show Induced Adj (tunnel a b d) from route_induced ..)
  have update (xs : List V) :
      patch (tunnel a b d) (place a b c) xs = patch (tunnel a b d) (place a b f) xs := by
    funext p
    unfold patch
    split
    · rfl
    · exact fixed_bank hc hf same (by assumption)
  have move := (executeRoute (P := P) (α := α) hz hc ok (tunnel_moves hc hf ok good same bal)
    (by rw [patch_eq ok.legal nd]; exact w.endState)).2
  rw [patch_eq ok.legal nd, update, patch_eq good.legal nd] at move
  exact w.trans move

theorem Schedule.execute {n : Nat} (w : Schedule a b z n s) (hz : port z)
    (hP : 0 < P) (hk : k+n ≤ P) :
    Execute a b P z (place a b (neutral a)) (tail P k) s (tail P (k+n)) := by
  induction w with
  | start =>
    obtain ⟨_,hl,_,hval⟩ := tail_spec (show k ≤ P by omega) hP
    refine .start ⟨(neutral_spec a b).1,?_,?_,hval,hl,.inl ?_⟩
    all_goals rcases hz with rfl|rfl <;> simp [place,neutral,opposite]
  | w _ good good' r r' eq bal ih =>
    exact (ih hk).route (d := W) hz r r' good good' eq bal
  | zPath _ good good' r r' eb eb' bal ih =>
    exact (ih hk).route (d := Z) hz ⟨r,eb⟩ ⟨r',eb'⟩ good good' (eb.trans eb'.symm) bal
  | supply _ _ _ l r good delta ih =>
    exact (ih (by omega)).supply hz (by omega) (by rcases hz with rfl|rfl <;> assumption) good delta
  | slide _ m direction ih =>
    exact (ih hk).internal m hz (by rcases direction with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl)

/-- The loading part of the interlock lemma at port x, with an explicit
private path of capacity P, initial deficit k, and final deficit k+a. -/
theorem loadingX (ha : 0 < a) (b : Nat) (enough : k+a ≤ P) :
    Execute a b P x (place a b (neutral a)) (tail P k)
      (place a b (fullX a)) (tail P (k+a)) :=
  (loadX a b).execute (.inl rfl) (by omega) enough

/-- The loading part of the interlock lemma at port y. Apply
`Execute.reverse` to unload either full placement. -/
theorem loadingY (hb : 0 < b) (hba : b ≤ 2*a) (enough : k+b ≤ P) :
    Execute a b P y (place a b (neutral a)) (tail P k)
      (place a b (fullY a b)) (tail P (k+b)) :=
  (loadY a b hba).execute (.inr rfl) (by omega) enough


/-! ## Edge-by-edge interpretation on the glued graph -/

def entry : Bits → Nat → Int
  | [], _ => 0
  | b :: _, 0 => if b then 1 else 0
  | _ :: l, i+1 => entry l i

def localOcc (s : Placement) (α : Bits) : Placement
  | outside i => entry α i
  | p => s p

def LocalAdj (z p q : V) :=
  (Adj p q ∧ (∀ i, p ≠ outside i) ∧ (∀ i, q ≠ outside i)) ∨
  (p = outside 0 ∧ q = z) ∨ (p = z ∧ q = outside 0) ∨
  (∃ i j, p = outside i ∧ q = outside j ∧ (i+1=j ∨ j+1=i))

theorem shift_delta (m : Shift α β) : ∃ i j : Nat, (i+1=j ∨ j+1=i) ∧
    ∀ k, entry β k - entry α k = (if k = j then 1 else 0) - (if k = i then 1 else 0) := by
  induction m with
  | left bs =>
    refine ⟨1,0,.inr rfl,?_⟩
    rintro (_|_|k) <;> simp [entry]
  | right bs =>
    refine ⟨0,1,.inl rfl,?_⟩
    rintro (_|_|k) <;> simp [entry]
  | cons _ _ ih =>
    obtain ⟨i,j,hij,hk⟩ := ih
    refine ⟨i+1,j+1,by omega,?_⟩
    rintro (_|k) <;> simp [entry,hk]

theorem LocalMove.concrete (hz : port z) (m : LocalMove a b z s α t β)
    (ls : Local a b P z s α) (lt : Local a b P z t β) :
    ∃ p q, LocalAdj z p q ∧ ∀ r, localOcc t β r - localOcc s α r =
      (if r = q then 1 else 0) - (if r = p then 1 else 0) := by
  cases m with
  | @interior s t p q slide =>
    have hp (i) : p ≠ outside i := by
      intro e
      have := slide.from_occ
      rw [e,ls.exterior] at this
      contradiction
    have hq (i) : q ≠ outside i := by
      intro e
      have := slide.to_occ
      rw [e,lt.exterior] at this
      contradiction
    refine ⟨p,q,.inl ⟨slide.adj,hp,hq⟩,?_⟩
    intro r
    cases r with
    | outside i => simp [localOcc,Ne.symm (hp i),Ne.symm (hq i)]
    | _ => exact slide.delta _
  | shift step =>
    obtain ⟨i,j,hij,hk⟩ := shift_delta step
    refine ⟨outside i,outside j,.inr (.inr (.inr ⟨i,j,rfl,rfl,hij⟩)),?_⟩
    intro r
    cases r <;> simp [localOcc,hk]
  | supply _ _ delta =>
    refine ⟨outside 0,z,.inr (.inl ⟨rfl,rfl⟩),?_⟩
    intro r
    cases r with
    | outside i => rcases hz with rfl|rfl <;> cases i <;> simp [localOcc,entry]
    | _ => simp [localOcc,delta]; omega

end Mobile.Interlock
