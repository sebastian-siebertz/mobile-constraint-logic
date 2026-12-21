module
public import Mobile.GraphAssembly
public import Mobile.Scale

/-! # Number of vertices in the assembled graph -/
@[expose] public section
noncomputable section
namespace Mobile.Board.Build
open Finset
variable {W E : Type} (G : Board W E) (A P : ℕ)

theorem core_card (e : E) :
    Fintype.card (Core G A e) = 12 * CapL G A e + 6 * CapR G A e + 3 := by
  let m := Equiv.ofBijective (enumerate G A e) (enumerate_bij G A e)
  rw [← Fintype.card_congr m]
  simp [CoreIndex]
  omega

variable [Fintype W] [Fintype E]

theorem node_card :
    Fintype.card (Node G A P) = Fintype.card W * (2*P) +
      ∑ e, (12 * CapL G A e + 6 * CapR G A e + 3) := by
  simp [Node,Fintype.card_sigma,core_card]

theorem node_bound (C : ℕ) :
    Fintype.card (Node G (G.scale C) (G.scale C + C)) ≤
      (Fintype.card W + Fintype.card E) * (36 * (G.scale C + C) + 3) := by
  rw [node_card,Nat.add_mul]
  apply Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
  let k := 36 * (G.scale C + C) + 3
  have bound : ∀ e : E, 12 * CapL G (G.scale C) e + 6 * CapR G (G.scale C) e + 3 ≤ k := by
    intro e
    unfold k CapL CapR
    have := G.fits C e false
    have := G.fits C e true
    omega
  calc
    _ ≤ ∑ _ : E, k := sum_le_sum (fun e _ => bound e)
    _ = _ := by simp [k]

end Mobile.Board.Build
