module
public import Mobile.BoardLine
public import Mobile.BoardGeometry
public import Mobile.Glue

/-! # Subdivision preserves the boundary order

In the displayed order each weighted edge joins successive vertices.
Thus the weighted graph is a subgraph of one path, and every component
is a path. Different edges have different lower endpoints.
-/
@[expose] public section
noncomputable section
namespace Mobile
variable {V E : Type}

structure Boundary (G : Board V E) extends Drawing G.underlying where
  consecutive : ∀ e v, ¬ (min (loc (G.port e false)) (loc (G.port e true)) < loc v ∧
    loc v < max (loc (G.port e false)) (loc (G.port e true)))
  ordered : ∀ e, loc (G.port e false) ≠ loc (G.port e true)
  simple : Function.Injective (fun e => min (loc (G.port e false)) (loc (G.port e true)))

namespace Stretch
open Sum Board.Build
variable {G : Board V E} (s : Board.Spine G)

def low (e : E) := G.gapIndex s.rank e
def along (e : E) (i : ℤ) := if asc s e then i else size G e - i

def position : W G → Point
  | inl v => markAt (s.rank v) 0
  | inr ⟨(e,i),_⟩ => markAt (low s e) (along s e i)

theorem position_inj : Function.Injective (position s) := by
  rintro (x|⟨⟨e,i⟩,hi⟩) (y|⟨⟨f,j⟩,hj⟩) h <;> simp only [position,mark_eq] at h
  · rw [s.inj h.1]
  · simp only at hj; simp only [along] at h; split at h <;> omega
  · simp only at hi; simp only [along] at h; split at h <;> omega
  · obtain rfl : e = f := s.distinct h.1
    have ij : i = j := by unfold along at h; split at h <;> omega
    subst j; rfl

def bottom (f : F G) :=
  if asc s f.val.1 then f.val.2 else size G f.val.1 - f.val.2 - 1

def fromPoint (f : F G) := markAt (low s f.val.1) (bottom s f)
def toPoint (f : F G) :=
  if bottom s f + 1 = size G f.val.1 then markAt (low s f.val.1 + 1) 0
  else markAt (low s f.val.1) (bottom s f+1)

theorem bot_range (f : F G) : 0 ≤ bottom s f ∧ bottom s f < size G f.val.1 := by
  have := f.property
  unfold bottom
  split <;> omega

theorem before (f : F G) : fromPoint s f < toPoint s f := by
  unfold fromPoint toPoint
  split <;> rw [Board.Build.compare] <;> omega

theorem lower_unique : Function.Injective (fromPoint s) := by
  rintro ⟨⟨e,i⟩,hi⟩ ⟨⟨f,j⟩,hj⟩ h
  simp only [fromPoint,mark_eq] at h
  obtain rfl : e = f := s.distinct h.1
  simp only [bottom] at h
  have ij : i = j := by split at h <;> omega
  subst j; rfl

theorem no_middle (f : F G) (v : W G) :
    ¬ (fromPoint s f < position s v ∧ position s v < toPoint s f) := by
  have := bot_range s f
  rcases v with x|⟨⟨e,i⟩,h⟩
  · unfold fromPoint toPoint
    split <;> simp only [position,Board.Build.compare] <;> omega
  · have a : 0 < along s e i ∧ along s e i < size G e := by
      simp only at h; unfold along; split <;> omega
    unfold fromPoint toPoint
    split <;> simp only [position,Board.Build.compare]
    · rintro ⟨b,c⟩
      have eq : e = f.val.1 := s.distinct (show low s e = low s f.val.1 by omega)
      rw [eq] at a b c
      omega
    · omega

theorem segment_ends (f : F G) :
    let l := position s ((stretch G).port f false)
    let r := position s ((stretch G).port f true)
    (l = fromPoint s f ∧ r = toPoint s f) ∨ (r = fromPoint s f ∧ l = toPoint s f) := by
  rcases f with ⟨⟨e,i⟩,h⟩
  have u := s.unit e
  change 0 ≤ i ∧ i < size G e at h
  change (position s (place G e (i+0)) = _ ∧ position s (place G e (i+1)) = _) ∨
    (position s (place G e (i+1)) = _ ∧ position s (place G e (i+0)) = _)
  have z : i ≠ size G e := by omega
  by_cases a : asc s e
  · left
    simp only [place,fromPoint,toPoint,bottom,Int.add_zero,low,a,ite_true,Board.gapIndex]
    unfold asc at a
    split_ifs <;> simp_all [position,along,asc,low,Board.gapIndex] <;> omega
  · right
    simp only [place,fromPoint,toPoint,bottom,Int.add_zero,low,a,ite_false,Board.gapIndex]
    unfold asc at a
    by_cases last : i+1 = size G e <;> split_ifs <;> simp_all [position,along,asc,low,Board.gapIndex] <;> omega

theorem no_weighted {x y : W G} (h : (stretch G).WeightedAdj x y) (z : W G) :
    ¬ (position s x < position s z ∧ position s z < position s y) := by
  obtain ⟨f,b,rfl,rfl⟩ := h
  have inv : ¬(toPoint s f < position s z ∧ position s z < fromPoint s f) :=
    fun a => (not_lt_of_ge (before s f).le) (lt_trans a.1 a.2)
  cases b <;> rcases segment_ends s f with ⟨l,r⟩|⟨l,r⟩ <;> simp only [Bool.not_false,Bool.not_true] <;>
    rw [l,r] <;> first | exact no_middle s f z | exact inv

def boundary : Boundary (stretch G) where
  loc := position s
  unique := position_inj s
  planar := by
    rintro i j k l (h|h) (u|u) ⟨a,b,c⟩
    · obtain ⟨w,x,rfl,rfl,h⟩ := h
      obtain ⟨y,z,rfl,rfl,u⟩ := u
      apply s.nested h u
      simp only [position,Board.Build.compare] at a b c
      omega
    · exact no_weighted s u _ ⟨b,c⟩
    · exact no_weighted s h _ ⟨a,b⟩
    · exact no_weighted s h _ ⟨a,b⟩
  consecutive := by
    intro f v
    rcases segment_ends s f with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r,min_eq_left (before s f).le,max_eq_right (before s f).le]
      exact no_middle s f v
    · rw [l,r,min_eq_right (before s f).le,max_eq_left (before s f).le]
      exact no_middle s f v
  ordered := by
    intro f
    rcases segment_ends s f with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
    · exact (before s f).ne
    · exact (before s f).ne'
  simple := by
    have lowEq (f : F G) :
        min (position s ((stretch G).port f false)) (position s ((stretch G).port f true)) =
          fromPoint s f := by
      rcases segment_ends s f with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
      · exact min_eq_left (before s f).le
      · exact min_eq_right (before s f).le
    intro f g h
    exact lower_unique s ((lowEq f).symm.trans (h.trans (lowEq g)))

end Stretch
end Mobile
