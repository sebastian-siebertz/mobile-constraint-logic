module
public import Mobile.BoardBase

@[expose] public section
/-! # From external selections to edge orientations -/
namespace Mobile.Physical
open Score Zigzag
abbrev Z := Zigzag.State

def depth : Pos → Int
  | .centre => 0
  | .L false => -1
  | .L true => -2
  | .R false => 1
  | .P => 2
  | .R true => 3

def vertex (z : Z) : Pair := (z.i,depth z.v)

def rdepth : Option Bool → Int
  | none => 2
  | some false => 1
  | some true => 3

def ldepth (b : Option Bool) : Int := if b = some true then -2 else -1

instance (h i j : Int) : Decidable (onR h i j) := by unfold onR; infer_instance

def sel (z : Z) (k : Int) : Int :=
  if k = z.i then depth z.v else if k = z.h then 0 else
  if onR z.h z.i (k+1) then rdepth (z.w (k+1)) else ldepth (z.w (k-1))

def arrows (P : Program) (z : Z) (e : E P) : Bool :=
  decide (e.val.2 < sel z e.val.1)

structure WF (P : Program) (pad : Bits) (z : Z) : Prop where
  current : Allowed P (vertex z)
  marker : 0 ≤ z.h ∧ z.h ≤ P.scan.last
  parity : z.i % 2 ≠ z.h % 2
  fixed : ∀ j, ¬Channel P.scan j → z.w j = some (pad j)
  pending : ∀ j, z.w j = none → onR z.h z.i j

variable {P : Program} {D : Int} {pad : Bits} {z : Z}

theorem depth_inj : Function.Injective depth := by
  intro x y
  cases x <;> try rename_i b; cases b
  all_goals cases y <;> try rename_i b; cases b
  all_goals simp [depth]

theorem rdepth_inj : Function.Injective rdepth := by
  intro x y
  cases x <;> try rename_i b; cases b
  all_goals cases y <;> try rename_i b; cases b
  all_goals simp [rdepth]

theorem rdepth_range (b : Option Bool) : 1 ≤ rdepth b ∧ rdepth b ≤ 3 := by
  cases b with
  | none => decide
  | some b => cases b <;> decide

theorem ldepth_range (b : Option Bool) : -2 ≤ ldepth b ∧ ldepth b ≤ -1 := by
  unfold ldepth; split <;> omega

theorem WF.site (h : WF P pad z) (k : Int) (lo : 0 ≤ k) (hi : k ≤ P.scan.last) :
    Allowed P (k,sel z k) := by
  by_cases e : k = z.i
  · subst k
    simpa [sel,vertex] using h.current
  have b := h.parity
  have c := h.marker
  have d := h.current
  simp only [Allowed,vertex] at d
  have := rdepth_range (z.w (k+1))
  have := ldepth_range (z.w (k-1))
  simp only [Allowed,sel,onR]
  split <;> [contradiction; skip]
  split
  · omega
  split <;> split <;> omega

theorem available_iff (large : Large P D) (h : WF P pad z) (v : V P) :
    (board P D large).Available (arrows P z) v ↔ sel z v.val.1 = v.val.2 := by
  constructor
  · intro avail
    have ok := v.property
    have legal := h.site _ ok.1 ok.2.1
    by_cases above : v.val.2 < sel z v.val.1
    · have step : EdgeAt P v.val := by
        simp only [EdgeAt,Allowed] at *; omega
      have stuck : decide (v.val.2 < sel z v.val.1) = false :=
        avail ⟨_,step⟩ false rfl
      simp [above] at stuck
    by_cases below : sel z v.val.1 < v.val.2
    · have step : EdgeAt P (v.val.1,v.val.2-1) := by
        simp only [EdgeAt,Allowed] at *; omega
      have dest : port P ⟨_,step⟩ true = v := Subtype.ext (by simp [port])
      have stuck : decide (v.val.2-1 < sel z v.val.1) = true :=
        avail ⟨_,step⟩ true dest
      simp only [decide_eq_true_eq] at stuck
      omega
    omega
  · intro e a b k
    have eq := congrArg Subtype.val k
    change (port P a b).val = v.val at eq
    rw [← eq] at e
    cases b <;> simp [port,arrows] at e ⊢ <;> omega

theorem sel_marker (h : WF P pad z) : sel z z.h = 0 := by
  have := h.parity
  simp [sel, show z.h ≠ z.i by omega]

theorem sel_current (z : Z) : sel z z.i = depth z.v := by simp [sel]

theorem sel_zero {k : Int} (e : sel z k = 0) : k = z.i ∨ k = z.h := by
  have := rdepth_range (z.w (k+1))
  have := ldepth_range (z.w (k-1))
  unfold sel at e
  split at e
  · exact .inl ‹_›
  split at e
  · exact .inr ‹_›
  split at e <;> omega

theorem sel_R {k : Int} (h : WF P pad z) (side : onR z.h z.i k) : sel z (k-1) = rdepth (z.w k) := by
  have := h.parity
  have ne : k-1 ≠ z.i ∧ k-1 ≠ z.h := by
    unfold onR at side
    split at side <;> omega
  simp [sel,ne.1,ne.2,side]

theorem sel_L {k : Int} (h : WF P pad z) (side : ¬onR z.h z.i k) :
    sel z (k+1) = ldepth (z.w k) := by
  have := h.parity
  have ne : k+1 ≠ z.i ∧ k+1 ≠ z.h ∧ ¬onR z.h z.i (k+1+1) := by
    unfold onR at *
    split at side <;> split <;> omega
  simp [sel,ne.1,ne.2.1,ne.2.2]

end Mobile.Physical
