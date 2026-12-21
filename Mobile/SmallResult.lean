module
public import Mobile.Main
public import Mobile.BoardBalance
public import Mobile.SmallOuter

/-! # The binary-cost reduction (§3.6)

Both prescribed states are at leaves with budget one. All sorts are
finite and bounded by explicit polynomials in the alphabet and word sizes.
-/
@[expose] public section
noncomputable section
namespace Mobile
open Words Compile Physical

namespace Compile

def unitEdgeCap (q n : ℕ) := (slots q n+2)*(2*cashCap q n)
def unitVertexCap (q n : ℕ) := slots q n + 4 + unitEdgeCap q n

end Compile

namespace Input
variable {H : Digraph} {q : ℕ} [DecidableRel H] (i : Input H q) (hq : 0 < q)

def word (j : Bool) : Word := if j then i.v else i.u

def tape (j : Bool) := initialBits (code H q i.n) (i.word j)
abbrev Q := SmallStrip.budgets i.program (budget q i.n) i.tape

abbrev augmented := SmallStrip.enlarged (big H q i.n hq) i.Q
  (SmallStrip.budgets_ok (big H q i.n hq) i.tape)

theorem proper : Stretch.Proper (i.augmented hq) := SmallStrip.proper _ _ _

abbrev unitVertices := Stretch.W (i.augmented hq)
abbrev unitEdges := Stretch.F (i.augmented hq)
abbrev unitBoard := Stretch.stretch (i.augmented hq)

def leaf (j : Bool) : State (i.unitVertices hq) (i.unitEdges hq) :=
  Stretch.encode (i.augmented hq) (Pendant.start (i.endpoint (i.word j)).h j)

abbrev unitTotal := (i.unitBoard hq).total (i.leaf hq false)

theorem leaf_cash (j : Bool) : (i.leaf hq j).q = 1 := rfl

theorem leaf_admissible (j : Bool) :
    (i.unitBoard hq).Admissible (i.unitTotal hq) (i.leaf hq j) := by
  constructor
  · have total (b : Bool) :
        (i.augmented hq).total (Pendant.start (i.endpoint (i.word b)).h b) = i.C hq :=
      (Pendant.total _ _ _ _ _ b).trans (i.admissible hq _).1
    unfold unitTotal unitBoard leaf
    rw [Stretch.total,Stretch.total,total,total]
  · apply (Stretch.lift_avail (i.proper hq)).mpr
    apply Pendant.leaf
    cases j <;> rfl

theorem unit_ends (f : i.unitEdges hq) :
    (i.unitBoard hq).port f false ≠ (i.unitBoard hq).port f true :=
  Stretch.ends _ (i.proper hq) f

theorem unit_cost (f : i.unitEdges hq) :
    ((i.unitBoard hq).cost f false = 2 ∧ (i.unitBoard hq).cost f true = 1) ∨
    ((i.unitBoard hq).cost f false = 1 ∧ (i.unitBoard hq).cost f true = 2) :=
  Stretch.costs _ f

theorem word_iff_unit :
    i.yes ↔ (i.unitBoard hq).Walk (i.leaf hq false) (i.leaf hq true) :=
  (i.word_iff_board hq).trans
    ((SmallStrip.augmented_walk (big H q i.n hq) i.tape).symm.trans
      (Stretch.walk_iff _ (i.proper hq) _ _).symm)

def unit_boundary : Boundary (i.unitBoard hq) := SmallStrip.outer _ _ _

theorem unit_width : Nonempty (Width.Decomposition (i.unitBoard hq).underlying 4) :=
  SmallStrip.pathwidth_four _ _ _

theorem charge_bound (e : Pendant.F (E i.program)) (b : Bool) :
    (i.augmented hq).cost e b ≤ cashCap q i.n := by
  cases e with
  | inl e =>
    have cap := Compile.price_bound H q i.n hq e b
    change (i.G hq).cost e b ≤ _
    unfold G
    unfold priceCap at cap
    unfold cashCap
    omega
  | inr j =>
    have cash : i.Q j ≤ cashCap q i.n := i.cash_bound hq (i.word j)
    have h : 2 ≤ i.Q j := SmallStrip.budgets_ok (big H q i.n hq) i.tape j
    change (if b then i.Q j else 1) ≤ _
    split <;> omega

theorem unit_size :
    Fintype.card (i.unitVertices hq) ≤ unitVertexCap q i.n ∧
    Fintype.card (i.unitEdges hq) ≤ unitEdgeCap q i.n := by
  have cap := Stretch.size_bound (i.augmented hq) _ (i.charge_bound hq)
  have w : Fintype.card (Pendant.W (V i.program)) ≤ slots q i.n + 4 := by
    simp only [Pendant.W,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
    exact Nat.add_le_add (board_size H q i.n).1 (Nat.le_refl _)
  have f : Fintype.card (Pendant.F (E i.program)) ≤ slots q i.n + 2 := by
    simp only [Pendant.F,Fintype.card_sum,Fintype.card_bool]
    exact Nat.add_le_add (board_size H q i.n).2 (Nat.le_refl _)
  have x := Nat.mul_le_mul_right (2*cashCap q i.n) f
  exact ⟨cap.1.trans (Nat.add_le_add w x),cap.2.trans x⟩

theorem unit_reduction :
    let G := i.unitBoard hq
    (i.yes ↔ G.Walk (i.leaf hq false) (i.leaf hq true)) ∧
    (∀ j, G.Admissible (i.unitTotal hq) (i.leaf hq j) ∧ (i.leaf hq j).q = 1) ∧
    (∀ f, G.port f false ≠ G.port f true ∧
      ((G.cost f false = 2 ∧ G.cost f true = 1) ∨
       (G.cost f false = 1 ∧ G.cost f true = 2))) ∧
    Nonempty (Boundary G) ∧
    Nonempty (Width.Decomposition G.underlying 4) ∧
    Fintype.card (i.unitVertices hq) ≤ unitVertexCap q i.n ∧
    Fintype.card (i.unitEdges hq) ≤ unitEdgeCap q i.n :=
  ⟨i.word_iff_unit hq,fun j => ⟨i.leaf_admissible hq j,i.leaf_cash hq j⟩,
    fun f => ⟨i.unit_ends hq f,i.unit_cost hq f⟩,⟨i.unit_boundary hq⟩,i.unit_width hq,i.unit_size hq⟩

end Input
end Mobile
