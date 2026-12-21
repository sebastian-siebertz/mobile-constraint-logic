module
public import Mobile.Loading
public import Mobile.Simulation
public import Mathlib.Data.Finset.Lattice.Fold

/-! # Choosing the offset and discharging the loading inequalities -/
@[expose] public section
namespace Mobile.Board
open Finset Interlock
variable {W E : Type} [Fintype E] (G : Board W E) (C : Nat)

def scale := 1 + max C (univ.sup G.peak)

theorem scale_gt : C < G.scale C := by unfold scale; omega

theorem fits (e : E) (b : Bool) : G.cost e b < G.scale C := by
  have h : G.peak e ≤ univ.sup G.peak := le_sup (mem_univ e)
  unfold peak at h
  unfold scale peak
  cases b <;> omega

theorem ratio (e : E) (b c : Bool) :
    G.scale C + G.cost e b ≤ 2*(G.scale C + G.cost e c) := by
  have := G.fits C e b
  omega

theorem majority : G.scale C + C < 2 * G.scale C := by
  have := G.scale_gt C
  omega

/-- Either endpoint may be used for x. The neutral-to-full routine
runs with a path of capacity A+C and initial deficit d. -/
theorem local_loading (e : E) (b : Bool) (d : Nat) :
    let A := G.scale C
    let a := A + G.cost e b
    let r := A + G.cost e (!b)
    let P := A + C
    (d + a ≤ P → Execute a r P Interlock.V.x (place a r (neutral a)) (tail P d)
      (place a r (fullX a)) (tail P (d+a))) ∧
    (d + r ≤ P → Execute a r P Interlock.V.y (place a r (neutral a)) (tail P d)
      (place a r (fullY a r)) (tail P (d+r))) := by
  have := G.scale_gt C
  exact ⟨loadingX (by omega) _,loadingY (by omega) (G.ratio C e (!b) b)⟩

end Mobile.Board
