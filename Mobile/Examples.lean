module
public import Mobile.Search
public import Mobile.Subdivision
public import Mobile.Loading

/-! # Regression examples
The one-edge example from the paper, its subdivision, and both extreme
loading schedules. No evaluation shortcut is needed for reachability.
-/
@[expose] public section
namespace Mobile.Examples

def single : Board Bool Unit where
  adj _ _ := False
  symm h := h
  port _ b := b
  cost _ b := if b then 5 else 3
  positive _ b := by cases b <;> decide

def start : State Bool Unit := ⟨fun _ => false,false,4⟩
def goal : State Bool Unit := ⟨fun _ => true,true,6⟩

theorem example_step : single.Step start goal := by
  apply Board.Step.turn (h := fun _ => false) (k := fun _ => true) ()
  · intro f n; exact (n (Subsingleton.elim _ _)).elim
  · decide
  · intro _ b eq; exact Eq.symm eq
  · intro _ b eq; exact Eq.symm eq
  · decide
  · decide

theorem return_step : single.Step goal start := single.reversible example_step

theorem wrong_budget : ¬ single.Walk start ⟨goal.h,goal.v,5⟩ := by
  intro p
  have eq := (single.conservation p).symm.trans (single.conservation (.single example_step))
  simp [Board.total,goal] at eq

open Subdivision

theorem enough : Travel 6 2 (directed 0 4) (directed 6 6) :=
  (subdivision (a := 3) (b := 5) (q := 4) (r := 6) (by decide) (by decide)).mpr (by decide)

theorem too_little : ¬ Travel 6 2 (directed 0 2) (directed 6 4) := by
  intro path
  have := (subdivision (a := 3) (b := 5) (q := 2) (r := 4) (by decide) (by decide)).mp path
  omega

open Interlock

theorem at_capacity_limit :
    Execute 1 2 2 V.y (place 1 2 (neutral 1)) (tail 2 0)
      (place 1 2 (fullY 1 2)) (tail 2 2) :=
  loadingY (by decide) (by decide) (by decide)

end Mobile.Examples
