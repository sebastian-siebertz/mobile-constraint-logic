module
public import Mobile.Boundary
public import Mobile.SmallStrip

/-! # The two budget paths fit in the gap after the first odd centre -/
@[expose] public section
noncomputable section
namespace Mobile.Physical.SmallStrip
open Geometry Sum
variable {S : Score.Program} {D : ℤ}

theorem gap (v : V S) : rank v ≤ -8 ∨ 5 ≤ rank v := by
  have a := cell_ok v
  unfold rank
  generalize cell v = p at *
  rcases p with ⟨n,k⟩
  open Bandwidth in
    cases k <;> simp [pos,distance,upper,valid,present,interior] at * <;> split <;> omega

def root (i : Bool) : ℤ := if i then -4 else -6
def penRank : Pendant.W (V S) → ℤ
  | inl v => rank v
  | inr (i,b) => if b then root i else root i+1

theorem limits (i : Bool) : -6 ≤ root i ∧ root i ≤ -4 := by cases i <;> decide

theorem penInj : Function.Injective (penRank (S := S)) := by
  rintro (v|⟨i,b⟩) (w|⟨j,c⟩) h
  · rw [rank_inj h]
  · have := gap v; have := limits j
    simp only [penRank] at h; split at h <;> omega
  · have := gap w; have := limits i
    simp only [penRank] at h; split at h <;> omega
  · cases i <;> cases b <;> cases j <;> cases c <;> simp [penRank,root] at h ⊢

variable (large : Large S D) (Q : Bool → ℕ) (hq : ∀ i, 2 ≤ Q i)
theorem nested {a b c d} (u : (enlarged large Q hq).adj a b) (v : (enlarged large Q hq).adj c d) :
    ¬ (penRank a < penRank c ∧ penRank c < penRank b ∧ penRank b < penRank d) := by
  have r : rank (one S) = -8 := rfl
  cases u with
  | plain u =>
    rename_i x y
    have := gap x
    have := gap y
    cases v with
    | plain v => exact (spine large).nested u v
    | out i | back i => have := limits i; simp only [penRank,ite_true]; omega
  | out i | back i =>
    have := limits i
    cases v with
    | plain v =>
      rename_i x y
      have := gap x
      have := gap y
      simp only [penRank,ite_true]; omega
    | out j | back j =>
      have := limits j
      simp only [penRank,ite_true]; omega

theorem pen_gap (e : E S) (i : Bool) :
    (board S D large).gapIndex rank e ≠ root i := by
  have := gap ((board S D large).port e false)
  have := gap ((board S D large).port e true)
  have := limits i
  unfold Board.gapIndex
  omega

theorem attach_index (i : Bool) :
    (enlarged large Q hq).gapIndex penRank (inr i) = root i := by
  change min (root i+1) (root i) = root i
  omega

def penSpine : (enlarged large Q hq).Spine where
  rank := penRank
  inj := penInj
  nested := nested large Q hq
  unit := by
    rintro (e|i)
    · exact (spine large).unit e
    · exact .inr rfl
  distinct := by
    rintro (e|i) (f|j) h
    · rw [show e = f from (spine large).distinct h]
    · rw [attach_index] at h; exact (pen_gap large e j h).elim
    · rw [attach_index] at h; exact (pen_gap large f i h.symm).elim
    · rw [attach_index,attach_index] at h
      cases i <;> cases j <;> simp [root] at h ⊢

def outer : Boundary (small large Q hq) := Stretch.boundary (penSpine large Q hq)

end Mobile.Physical.SmallStrip
