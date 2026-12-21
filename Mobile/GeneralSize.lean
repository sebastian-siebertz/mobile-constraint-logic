module
public import Mobile.CompileTime
public import Mobile.BoundaryWalk

/-! # Cost of the reduction from arbitrary unary boards to token sliding

Use the list and unit-cost lookup model of `CompileTime`. The two
enumerations contain each input name exactly once. Adjacency, ports,
costs and prescribed heads are tables indexed by input names. A unary
cost or budget contributes its value to the input measure. We charge
separately for a dense adjacency table and for probing every pair.
-/
@[expose] public section
noncomputable section
namespace Mobile.General
open Finset Board.Build
variable {W E : Type}

/-- An explicit enumeration for each of the two input sorts. -/
structure Names (α : Type) where
  items : List α
  covers : ∀ a, a ∈ items
  unique : items.Nodup

theorem Names.all [Fintype E] [DecidableEq E] (es : Names E) :
    es.items.toFinset = univ := by
  ext e
  simp [es.covers e]

variable [Fintype E] (G : Board W E) (ws : Names W) (es : Names E)
    (s t : State W E)

/-- Counts both fees even when one is much larger. Ignoring the ordinary
edges in this measure strengthens the resulting bound. -/
def input := 1 + ws.items.length + es.items.length + s.q + t.q +
  ∑ e, (G.cost e false + G.cost e true)

theorem measured [DecidableEq E] : input G ws es s t =
    1 + ws.items.length + es.items.length + s.q + t.q +
      (es.items.map fun e => G.cost e false + G.cost e true).sum := by
  rw [input,←List.sum_toFinset _ es.unique,es.all]

def balance (s : State W E) := s.q + (es.items.map (G.gap s.h)).sum

def maximum (l : List E) := l.foldr (fun e k => max (G.peak e) k) 0

theorem balance_eq [DecidableEq E] : balance G es s = G.total s := by
  rw [balance,← List.sum_toFinset _ es.unique,es.all,Board.total]

theorem maximum_eq [DecidableEq E] : maximum G es.items = univ.sup G.peak := by
  suffices ∀ l : List E, maximum G l = l.toFinset.sup G.peak by
    rw [this,es.all]
  intro l
  induction l with
  | nil => simp [maximum]
  | cons e l ih =>
    rw [show maximum G (e::l) = max (G.peak e) (maximum G l) from rfl,ih]
    simp

theorem offset_eq [DecidableEq E] :
    1 + max (balance G es s) (maximum G es.items) = G.scale (G.total s) := by
  rw [balance_eq,maximum_eq,Board.scale]

theorem scale_bound : G.scale (G.total s) ≤ input G ws es s t := by
  have sum : ∑ e, G.gap s.h e ≤ ∑ e, (G.cost e false + G.cost e true) := by
    apply sum_le_sum
    intro e _
    unfold Board.gap Board.peak
    omega
  have peak : univ.sup G.peak ≤ ∑ e, (G.cost e false + G.cost e true) := by
    apply Finset.sup_le
    intro e he
    apply le_trans _ (single_le_sum (f := fun e => G.cost e false + G.cost e true)
      (fun _ _ => Nat.zero_le _) he)
    unfold Board.peak
    omega
  unfold Board.scale Board.total input
  omega

theorem path_bound : P G (G.total s) ≤ 2 * input G ws es s t := by
  have := scale_bound G ws es s t
  have := G.scale_gt (G.total s)
  unfold P
  omega

theorem fee_bound (e : E) (b : Bool) : G.cost e b ≤ input G ws es s t :=
  le_trans (le_of_lt (G.fits (G.total s) e b)) (scale_bound G ws es s t)

def nodes (n : ℕ) := n * (4*n) + n * (36*n+5)
def trials (n : ℕ) := n * (4*n) + n*n + n*(9+72*n)

abbrev names := Emit.vertices G (G.scale (G.total s)) _ (P_pos G (G.total s)) ws.items es.items
abbrev candidates := Emit.trials G (G.scale (G.total s)) (P G (G.total s)) ws.items es.items

theorem names_bound : (names G ws es s).length ≤ nodes (input G ws es s t) := by
  have k := scale_bound G ws es s t
  have p := path_bound G ws es s t
  have w : ws.items.length ≤ input G ws es s t := by unfold input; omega
  have e : es.items.length ≤ input G ws es s t := by unfold input; omega
  apply (Emit.vertices_bound G (G.scale (G.total s)) _ (P_pos G (G.total s)) ws.items es.items _
    (fee_bound G ws es s t)).trans
  exact Nat.add_le_add (Nat.mul_le_mul w (by omega)) (Nat.mul_le_mul e (by omega))

theorem trial_bound :
    (candidates G ws es s).length ≤ trials (input G ws es s t) := by
  have k := scale_bound G ws es s t
  have p := path_bound G ws es s t
  have w : ws.items.length ≤ input G ws es s t := by unfold input; omega
  have e : es.items.length ≤ input G ws es s t := by unfold input; omega
  apply (Emit.trial_bound G (G.scale (G.total s)) (P G (G.total s))
    ws.items es.items _ (fee_bound G ws es s t)).trans
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul w (by omega)) (Nat.mul_le_mul w w))
    (Nat.mul_le_mul e (by omega))

/-- The semantics of the lists and the count of written vertex names,
including both ends of each emitted edge. -/
structure Printed where
  value : Sliding
  lists : Input.Lists value.U
  ticks : ℕ

def Printed.correct (o : Printed) :=
  ∀ i j : o.value.U, i ∈ o.lists.nodes ∧
    (o.value.graph.edge i j ↔ (i,j) ∈ o.lists.edges ∨ (j,i) ∈ o.lists.edges) ∧
    (i ∈ o.lists.source ↔ o.value.start.occ i = 1) ∧
    (i ∈ o.lists.goal ↔ o.value.finish.occ i = 1)

def Printed.written (o : Printed) :=
  o.lists.nodes.length + 2*o.lists.edges.length +
    o.lists.source.length + o.lists.goal.length

theorem Printed.card {o : Printed} (h : o.correct) :
    Fintype.card o.value.U ≤ o.lists.nodes.length := by
  classical
  have eq : o.lists.nodes.toFinset = univ := by
    ext x
    simp [(h x x).1]
  rw [←Finset.card_univ,←eq]
  exact List.toFinset_card_le _

def no (steps : ℕ) : Printed :=
  ⟨Sliding.negative,⟨[false,true],[],[false],[true]⟩,steps+4⟩

theorem no_spec (steps : ℕ) : (no steps).correct := by
  suffices ∀ i j : Bool, i ∈ ([false,true] : List Bool) ∧
    (False ↔ (i,j) ∈ ([] : List (Bool × Bool)) ∨ (j,i) ∈ []) ∧
    (i ∈ [false] ↔ (Sliding.atSide false).occ i = 1) ∧
    (i ∈ [true] ↔ (Sliding.atSide true).occ i = 1)
      by exact this
  intro i j
  cases i <;> simp [Sliding.atSide]

/-- Read the unary input, prepare dense ordinary adjacency, compute
the two balances and maximum by three passes through the edge list,
then compare totals and compute A and P. -/
def prep := input G ws es s t + ws.items.length*ws.items.length + 3*es.items.length + 4

def cap (n : ℕ) := 8 + 4*n + n*n + 3*nodes n + 2*trials n

theorem prep_bound :
    prep G ws es s t + 4 + 3*nodes (input G ws es s t) +
      2*trials (input G ws es s t) ≤ cap (input G ws es s t) := by
  have w : ws.items.length ≤ input G ws es s t := by unfold input; omega
  have e : es.items.length ≤ input G ws es s t := by unfold input; omega
  have := Nat.mul_le_mul w w
  unfold prep cap
  omega

variable [DecidableEq W] [DecidableEq E] [DecidableRel G.adj]
    [Fintype W] (ne : ∀ e, G.port e false ≠ G.port e true)
    (hs : G.Available s.h s.v) (ht : G.Available t.h t.v)

/-- Emit one vertex stream and two filtered copies, then the candidate
edge stream and its filtered image. Each generation or test uses a
constant number of table lookups and arithmetic operations. -/
def normal (eq : G.total s = G.total t) : Printed :=
  let C := G.total s
  let A := G.scale C
  let hp := P_pos G C
  let vs := names G ws es s
  let ts := candidates G ws es s
  ⟨⟨_,inferInstance,target G C,image G C s,image G C t,
      equal_size G _ ne ⟨rfl,hs⟩ ⟨eq.symm,ht⟩⟩,
    ⟨vs,ts.filterMap (Emit.emit G A _ hp),
      vs.filter (fun i => Emit.markAt G A (P G C) s i = 1),
      vs.filter (fun i => Emit.markAt G A (P G C) t i = 1)⟩,
    prep G ws es s t + 3*vs.length + 2*ts.length⟩

theorem normal_spec (eq : G.total s = G.total t) :
    (normal G ws es s t ne hs ht eq).correct := by
  have fit (u : State W E) (e : G.total u = G.total s) :
      G.scale (G.total s) + u.q ≤ P G (G.total s) := by
    unfold P
    exact Nat.add_le_add (le_refl _) (by rw [←e]; exact Nat.le_add_right ..)
  intro i j
  exact ⟨Emit.vertices_mem _ _ _ _ ws.covers es.covers i,
    Emit.emitted_iff _ _ _ _ ws.covers es.covers i j,
    Emit.tokens_mem _ _ _ _ ws.covers es.covers s (fit s rfl) i,
    Emit.tokens_mem _ _ _ _ ws.covers es.covers t (fit t eq.symm) i⟩

theorem normal_bound (eq : G.total s = G.total t) :
    let o := normal G ws es s t ne hs ht eq
    o.written ≤ o.ticks ∧ o.ticks ≤ cap (input G ws es s t) := by
  constructor
  · have a := List.length_filterMap_le
      (Emit.emit G (G.scale (G.total s)) _ (P_pos G (G.total s))) (candidates G ws es s)
    have b (u : State W E) : (Emit.tokens G (G.scale (G.total s)) _
        (P_pos G (G.total s)) ws.items es.items u).length ≤ (names G ws es s).length :=
      List.length_filter_le _ _
    have c := b s
    have d := b t
    simp only [Printed.written,normal,Emit.tokens,names] at c d ⊢
    omega
  · simp only [normal]
    have := prep_bound G ws es s t
    have := names_bound G ws es s t
    have := trial_bound G ws es s t
    omega

/-- The test uses exactly the two list balances. Proofs of equalities
only transport indices of the vertex type. -/
def run : Printed :=
  if eq : balance G es s = balance G es t then
    normal G ws es s t ne hs ht (by rwa [←balance_eq G es s,←balance_eq G es t])
  else no (prep G ws es s t)

theorem run_value :
    (run G ws es s t ne hs ht).value = G.reduce ne s t hs ht := by
  unfold run Board.reduce
  simp only [balance_eq]
  split <;> rfl

theorem run_bound :
    let o := run G ws es s t ne hs ht
    o.correct ∧ o.written ≤ o.ticks ∧ o.ticks ≤ cap (input G ws es s t) := by
  unfold run
  split
  · exact ⟨normal_spec G ws es s t ne hs ht _,normal_bound G ws es s t ne hs ht _⟩
  · refine ⟨no_spec _,?_,?_⟩
    · change 4 ≤ prep G ws es s t + 4
      omega
    · change prep G ws es s t + 4 ≤ _
      have := prep_bound G ws es s t
      omega

open Time.Poly in
theorem degree : Time.Poly 2 cap := by
  have v : Time.Poly 2 nodes :=
    add (mul var (mul (const 4) var)) (mul var (add (mul (const 36) var) (const 5)))
  have e : Time.Poly 2 trials :=
    add (add (mul var (mul (const 4) var)) (mul var var))
      (mul var (add (const 9) (mul (const 72) var)))
  exact add (add (add (add (const 8) (mul (const 4) var))
    (mul var var)) (mul (const 3) v)) (mul (const 2) e)

/-- All finite boards with distinct endpoints admit the simulation and
the quadratic construction. The spine is needed only for outerplanarity. -/
theorem arbitrary :
    let o := run G ws es s t ne hs ht
    (G.Walk s t ↔ o.value.yes) ∧ o.correct ∧
    Fintype.card o.value.U ≤ o.lists.nodes.length ∧
    o.written ≤ o.ticks ∧ o.ticks ≤ cap 1 * (input G ws es s t + 1)^2 := by
  have bound := run_bound G ws es s t ne hs ht
  refine ⟨?_,bound.1,Printed.card bound.1,bound.2.1,bound.2.2.trans (degree.bound _)⟩
  rw [run_value]
  exact G.reduce_correct ne s t hs ht

theorem spine_reduction (d : G.Spine) :
    let o := run G ws es s t ne hs ht
    (G.Walk s t ↔ o.value.yes) ∧ o.value.outer ∧ o.correct ∧
    o.written ≤ o.ticks ∧ o.ticks ≤ cap 1 * (input G ws es s t + 1)^2 := by
  obtain ⟨yes,correct,_,bounds⟩ := arbitrary G ws es s t ne hs ht
  refine ⟨yes,?_,correct,bounds⟩
  rw [run_value]
  exact G.reduce_outer ne s t hs ht d

/-- For a cut-open outer walk, repeated visits to a vertex may be in
different positions in the boundary order. The proof of the time bound
does not read or construct any drawing. -/
theorem reduction (d : G.BoundaryWalk) :
    let o := run G ws es s t ne hs ht
    (G.Walk s t ↔ o.value.yes) ∧ o.value.outer ∧ o.correct ∧
    o.written ≤ o.ticks ∧ o.ticks ≤ cap 1 * (input G ws es s t + 1)^2 := by
  obtain ⟨yes,correct,_,bounds⟩ := arbitrary G ws es s t ne hs ht
  refine ⟨yes,?_,correct,bounds⟩
  rw [run_value]
  unfold Board.reduce
  split
  · exact ⟨d.drawing _ (P_pos G _)⟩
  · exact Sliding.negative_outer

theorem cycle_reduction (d : G.BoundaryCycle) :
    let o := run G ws es s t ne hs ht
    (G.Walk s t ↔ o.value.yes) ∧ o.value.outer ∧ o.correct ∧
    o.written ≤ o.ticks ∧ o.ticks ≤ cap 1 * (input G ws es s t + 1)^2 :=
  reduction G ws es s t ne hs ht d.cut

end Mobile.General
