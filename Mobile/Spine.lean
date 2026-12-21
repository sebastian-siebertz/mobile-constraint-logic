module
public import Mobile.RoutineBase
public import Mathlib.Order.Prod.Lex.Basic

/-! # Outerplane embeddings after attachment

Order the private paths just after their base vertices. Insert the remaining
vertices of each interlock before the next base vertex, reversing the local
order if necessary. Lexicographic coordinates avoid any uniform size bound.
-/
@[expose] public section
noncomputable section
namespace Mobile
variable {W E U : Type}

abbrev Point := ℤ ×ₗ ℤ

structure Drawing (edge : U → U → Prop) where
  loc : U → Point
  unique : Function.Injective loc
  planar : ∀ {i j k l}, edge i j → edge k l →
    ¬ (loc i < loc k ∧ loc k < loc j ∧ loc j < loc l)

namespace Board
def gapIndex (G : Board W E) (r : W → ℤ) (e : E) :=
  min (r (G.port e false)) (r (G.port e true))

structure Spine (G : Board W E) where
  rank : W → ℤ
  inj : Function.Injective rank
  nested : ∀ {w x y z}, G.adj w x → G.adj y z →
    ¬ (rank w < rank y ∧ rank y < rank x ∧ rank x < rank z)
  unit : ∀ e, rank (G.port e false)+1 = rank (G.port e true) ∨
    rank (G.port e true)+1 = rank (G.port e false)
  distinct : Function.Injective (G.gapIndex rank)

end Board
end Mobile
