module
public import Mobile.Hardness
public import Mobile.GeneralSize

/-! # The complexity conclusions

We expose the external H-word hypothesis, the three composed reductions,
and the two uniform deciders together. The polynomial bounds refer to the
register and list models specified in Memory, CompileTime and CompileMCL.
The general unary simulation, including unequal totals, is General.reduction.
-/
@[expose] public section
namespace Mobile.Complexity
open Words Space

/-- All input vertices have names. The main and recursive registers
are charged by the number of bits in a configuration. -/
def SlidingMembership : Prop :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] (G : Graph U) [DecidableRel G.edge]
    (vs : Roster U) (s t : G.Placement),
    let n := Fintype.card U
    (Token.decideReach G vs s t = true ↔ G.Reach s t) ∧
    Fintype.card (U → Bool) = 2^n ∧
    (search (Token.decode G) n s t).Fits n (scratch n) (limit n)

/-- b bits suffice for each input number. This covers binary and unary
costs. The recursion may use an additional bit for each weighted edge. -/
def LogicMembership : Prop :=
  ∀ {W E : Type} [Fintype W] [Fintype E] [DecidableEq W] [DecidableEq E]
    (G : Board W E) [DecidableRel G.adj] (vs : Roster W) (es : Roster E)
    {b : ℕ} (s t : State W E), s.q < 2^b → t.q < 2^b → (∀ e i, G.cost e i < 2^b) →
    let d := Fintype.card W + Fintype.card E
    let bits := b + Fintype.card E
    let n := d + bits
    (Logic.decideReach G vs es b s t = true ↔ G.Walk s t) ∧
    (∃ r, Logic.readState bits r = s) ∧ (∃ r, Logic.readState bits r = t) ∧
    Fintype.card (Logic.Register W E bits) ≤ 2^n ∧
    (search (Logic.readState bits) d s t).Fits n (scratch n) (scratch n+d*(3*n+1)) ∧
    scratch n+d*(3*n+1) ≤ limit n

theorem membership : SlidingMembership ∧ LogicMembership := by
  constructor
  · intro U f d G r vs s t
    exact Token.membership G vs s t
  · intro W E w e a c G r vs es b s t u v h
    exact Logic.membership G vs es s t u v h

theorem quadratic : Time.Poly 2 limit := by
  open Time.Poly in
    exact add (mul (const 12) (add var (const 1))) (mul var (add (mul (const 3) var) (const 1)))

/-- For each language in the source class, use its certified H-word
algorithm followed by the fixed generators. Hardness transfers to all
three promised classes. Membership holds even without those promises. -/
theorem complete {H : Digraph} [DecidableRel H] {q : ℕ} (hq : 0 < q)
    (PSPACE : Language → Prop) (certified : FirstStage H q → Prop)
    (wrochna : ∀ L, PSPACE L → ∃ A, certified A ∧ ∀ x, L x ↔ (A.words x).yes) :
    (∀ L, PSPACE L → ∃ A, certified A ∧
      Polynomial (fun x => A.ticks x + (A.words x).originalWork hq) ∧
      Polynomial (fun x => A.ticks x + (A.words x).binaryWork hq) ∧
      Polynomial (fun x => A.ticks x + ((A.words x).run hq).2) ∧
      ∀ x, Targets L x (A.words x) hq) ∧
    SlidingMembership ∧ LogicMembership ∧ Time.Poly 2 limit :=
  ⟨transfer hq PSPACE certified wrochna,membership.1,membership.2,quadratic⟩

end Mobile.Complexity
