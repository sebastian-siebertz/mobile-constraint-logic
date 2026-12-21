module
public import Mobile.Reduction

@[expose] public section
/-! # Edge presentation of the zigzag

Use all binary channels. A forced operation can be given identical labels
for both settings. Indices run from 0 to m+1, and depth increases along
L₁, L₀, centre, R₀, P₀, R₁. Unused outer arms are omitted.
-/
namespace Mobile.Physical
open Score Zigzag
variable (P : Program)

abbrev Pair := Int × Int

def Allowed (x : Pair) : Prop :=
  0 ≤ x.1 ∧ x.1 ≤ P.scan.last ∧ -2 ≤ x.2 ∧ x.2 ≤ 3 ∧
  (x.2 < 0 → 2 ≤ x.1) ∧ (0 < x.2 → x.1 + 2 ≤ P.scan.last)

def EdgeAt (a : Pair) := Allowed P a ∧ Allowed P (a.1,a.2+1)
abbrev V := {x : Pair // Allowed P x}
abbrev E := {a : Pair // EdgeAt P a}

/-- One orientation of ordinary adjacency. -/
inductive Link : Pair → Pair → Prop where
  | zig (i : Int) : Link (i,0) (i+1,0)
  | match0 (j : Int) : Link (j-1,1) (j+1,-1)
  | match1 (j : Int) : Link (j-1,3) (j+1,-2)
  | write0 (j : Int) : Link (j-1,2) (j+1,-1)
  | write1 (j : Int) : Link (j-1,2) (j+1,-2)

def port (a : E P) : Bool → V P
  | false => ⟨a.val,a.property.1⟩
  | true => ⟨(a.val.1,a.val.2+1),a.property.2⟩

variable (D : Int)

def value (x : Pair) : Int :=
  if x.2 = 0 then (if x.1 = 0 ∨ x.1 = P.scan.last then 0 else -2*D)
  else if x.2 = 2 then -2*D
  else if x.2 < 0 then (P.table (x.1-1) (decide (x.2 = -2))).l
  else (P.table (x.1+1) (decide (x.2 = 3))).r

def offset (a : Pair) : Int :=
  if a.2 = 0 ∨ a.2 = 2 then -2*D + (P.table (a.1+1) (decide (a.2 = 2))).f
  else -3*D

def Large : Prop := ∃ B : Int, 0 ≤ B ∧ 1 + ((P.length : Int)+1)*B < D ∧
  ∀ j, Channel P.scan j → ∀ s,
    -B ≤ (P.table j s).l ∧ (P.table j s).l ≤ B ∧
    -B ≤ (P.table j s).r ∧ (P.table j s).r ≤ B ∧
    -B ≤ (P.table j s).f ∧ (P.table j s).f ≤ B

variable {P D}
theorem Large.pos (large : Large P D) : 0 < D := by
  obtain ⟨B,h,b,_⟩ := large
  have := Int.mul_nonneg (show 0 ≤ (P.length:Int)+1 by omega) h
  omega

theorem Large.label (large : Large P D) {j} (ch : Channel P.scan j) (s : Bool) :
    -D < (P.table j s).l ∧ (P.table j s).l < D ∧
    -D < (P.table j s).r ∧ (P.table j s).r < D ∧
    -D < (P.table j s).f ∧ (P.table j s).f < D := by
  obtain ⟨B,h,b,hh⟩ := large
  have := hh j ch s
  rw [Int.add_mul,Int.one_mul] at b
  have := Int.mul_nonneg (show 0 ≤ (P.length:Int) by omega) h
  omega

theorem value_bound (large : Large P D) {x} (ok : Allowed P x) :
    -2*D ≤ value P D x ∧ value P D x ≤ D := by
  have := large.pos
  unfold Allowed at ok
  unfold value
  split
  · split <;> omega
  split
  · omega
  split
  · have := large.label (j := x.1-1) (by unfold Channel; omega) (decide (x.2 = -2))
    omega
  · have := large.label (j := x.1+1) (by unfold Channel; omega) (decide (x.2 = 3))
    omega

theorem offset_bound (large : Large P D) {a} (ok : EdgeAt P a) :
    -3*D ≤ offset P D a ∧ offset P D a ≤ -D := by
  have := large.pos
  simp only [offset]
  split
  · simp only [EdgeAt,Allowed] at ok
    have := large.label (j := a.1+1) (by unfold Channel; omega) (decide (a.2 = 2))
    omega
  · omega

def price (P : Program) (D : Int) (a : E P) (b : Bool) :=
  6*D + offset P D a.val + value P D (port P a b).val

theorem price_bound (large : Large P D) (a : E P) (b : Bool) :
    D ≤ price P D a b ∧ price P D a b ≤ 6*D := by
  have := value_bound large (port P a b).property
  have := offset_bound large a.property
  unfold price; omega

def board (P : Program) (D : Int) (large : Large P D) : Board (V P) (E P) where
  adj x y := Link x.val y.val ∨ Link y.val x.val
  symm f := f.symm
  port := port P
  cost a b := (price P D a b).toNat
  positive a b := by have := price_bound large a b; have := large.pos; omega

end Mobile.Physical
