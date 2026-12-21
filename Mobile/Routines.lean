module
public import Mobile.RoutinePath
public import Mobile.GraphStandard
public import Mobile.GraphSize

/-! # The finite token-sliding simulation

For any finite board with distinct ends on each weighted edge and
admissible endpoints of the same conserved total, the two encoded
independent sets have equal size and communicate exactly when the two
mobile configurations do. No hypotheses about possible slide sequences
or the behavior of interlocks are needed.
-/
@[expose] public section
noncomputable section
namespace Mobile.Board.Build
open Interlock Sum Finset
open scoped Classical
variable {W E : Type} [Fintype W] [Fintype E] (G : Board W E) (C : ℕ)
    (ne : ∀ e, G.port e false ≠ G.port e true)

def P := G.scale C + C

omit [Fintype W] in
theorem P_pos : 0 < P G C := by unfold P; have := G.scale_gt C; omega

abbrev target := graph G (G.scale C) (P G C) (P_pos G C)
abbrev image := encode G (G.scale C) (P_pos G C)

def routines (ne : ∀ e, G.port e false ≠ G.port e true) :
    (assembly G (G.scale C) (P G C) (P_pos G C) ne).Routines C where
  encode := image G C
  neutral := idle G (G.scale C) (P_pos G C)
  standard := by
    intro S good
    have bd : G.scale C + S.q ≤ P G C := by
      have := good.1; unfold total at this; unfold P; omega
    have shape := single_ok bd S.v (fun e => (full_legal G (G.scale C) S.h e).1)
    exact standard G _ _ _ ne rfl S _ good
      (fun w i => shape.occ (P_pos G C) (.inl (w,i)))
      (fun e l => shape.occ (P_pos G C) (.inr ⟨e,l⟩))
  paths := fun h x y q _ m hd => paths G _ _ h x y q m hd
  unload := by
    intro h e q x good pay
    have bound : q ≤ C := by
      have := good.1; simp only [total] at this; omega
    have mv := loading (G := G) (h := h) (e := e) (C := C) (P_pos G C) rfl
      good.2 (q-G.cost e (h e)) (by unfold P; omega)
    rw [show q - G.cost e (h e) + G.cost e (h e) = q by omega] at mv
    exact (target G C).reverse mv
  across := fun h k e d off flip left right fit =>
    across G _ (P_pos G C) ne h k e d off flip left right (by unfold P; omega)

include ne in
theorem simulation {s t : State W E} (hs : G.Admissible C s) (ht : G.Admissible C t) :
    G.Walk s t ↔ (target G C).Reach (image G C s) (image G C t) :=
  Assembly.simulation _ (routines G C ne) (G.scale_gt C) hs ht


include ne in
theorem token_total {s : State W E} (hs : G.Admissible C s) :
    P G C + ∑ i, (image G C s).occ i = ∑ b, cap G (G.scale C) (P G C) b := by
  let D := assembly G (G.scale C) (P G C) (P_pos G C) ne
  obtain ⟨ok,enc⟩ := (routines G C ne).standard s hs
  have bal := sum_congr (s₁ := Finset.univ) rfl
    (fun b _ => D.balance (image G C s) ok b)
  change G.Encodes (G.scale C) s (D.view (image G C s)) at enc
  rw [sum_add_distrib, sum_fiberwise, enc.sum, hs.1] at bal
  exact bal

include ne in
theorem equal_size {s t : State W E} (hs : G.Admissible C s) (ht : G.Admissible C t) :
    ∑ i, (image G C s).occ i = ∑ i, (image G C t).occ i :=
  Nat.add_left_cancel ((token_total G C ne hs).trans (token_total G C ne ht).symm)

end Mobile.Board.Build
