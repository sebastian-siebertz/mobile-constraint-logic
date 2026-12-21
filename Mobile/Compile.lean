module
public import Mobile.CompileTable

@[expose] public section

/-!
# Compiling the word problem into zigzag channels

The program uses binary channels throughout. At a forced position the
labels for the two choices are identical. Its graph can therefore be
processed using the same two arms for every position.

'encoding' discharges every indexing hypothesis of 'Mobile.Encoding'.
'word_iff_zigzag' requires no further assumption on the correspondence
between row edits, tape coordinates, or tests.
-/

namespace Mobile.Compile

abbrev Other := Int → Int → Bool → Zigzag.Tape → Prop

variable (H : Words.Digraph) [DecidableRel H] (q n : Nat) (other : Other)

def program : Score.Program where
  length := (table H q n).length
  two := by have := table_length H q n; have := count_two q n; omega
  even := by
    have := table_length H q n
    unfold Layout.count at this
    omega
  table j := (lookup (table H q n) j).eval
  mono j := (lookup (table H q n) j).mono
  mutableBit _ := True
  other := other

theorem length_eq :
    ((program H q n other).length : Int) = Layout.count q n := table_length H q n

@[simp] theorem mutable (j : Int) :
    (program H q n other).scan.mutableBit j := trivial

theorem last_eq : (program H q n other).scan.last = Layout.count q n + 1 := by
  change ((program H q n other).length : Int) + 1 = _
  rw [length_eq]

theorem read (x : Tape) :
    (Score.indices (program H q n other).length).map
      ((program H q n other).chosen x) = Layout.labels H q (unpack q n x) :=
  (indexed x (table H q n)).trans (table_labels H q n x)

theorem roundtrip (l : Blocks) (h : l.length = n) :
    Layout.layout H q none (unpack q n (pack q l)) = Layout.layout H q none l := by
  subst n
  exact layout_roundtrip q H none l 1

theorem labels (l : Blocks) (h : l.length = n) :
    (Score.indices (program H q n other).length).map
      ((program H q n other).chosen (pack q l)) = Layout.labels H q l := by
  rw [read, Layout.labels, Layout.labels, roundtrip H q n l h]
  have hl : (unpack q n (pack q l)).length = n := unpack_length q _ _ _
  rw [hl,h]

theorem pack_channel {l r : Blocks} (hl : l.length = n) (hr : l.length = r.length)
    {j : Int} (hne : pack q l j ≠ pack q r j) :
    Zigzag.Channel (program H q n other).scan j := by
  unfold Zigzag.Channel
  rw [last_eq,count_width]
  have h : pack q l j = true ∨ pack q r j = true := by
    cases h₁ : pack q l j <;> cases h₂ : pack q r j <;> simp_all
  rcases h with h | h
  · have := pack_range q l 1 j h
    rw [hl] at this
    omega
  · have := pack_range q r 1 j h
    rw [← hr,hl] at this
    omega

theorem encoding_even (l r : Blocks) (hl : l.length = n)
    (h : l.map Layout.Bits.upper = r.map Layout.Bits.upper)
    (j : Int) (hne : pack q l j ≠ pack q r j) :
    Zigzag.CanEdit (program H q n other).scan 0 j := by
  have hr : l.length = r.length := by simpa using congrArg List.length h
  have hp : j % 2 ≠ 1 % 2 := fun e => hne (pack_same_upper q l r h 1 j e)
  exact ⟨pack_channel H q n other hl hr hne, by omega, trivial⟩

theorem encoding_odd (l r : Blocks) (hl : l.length = n)
    (h : l.map Layout.Bits.lower = r.map Layout.Bits.lower)
    (j : Int) (hne : pack q l j ≠ pack q r j) :
    Zigzag.CanEdit (program H q n other).scan (program H q n other).scan.last j := by
  have hr : l.length = r.length := by simpa using congrArg List.length h
  have hp : j % 2 = 1 % 2 := by
    apply Classical.byContradiction
    intro e
    exact hne (pack_same_lower q l r h 1 j e)
  have := (program H q n other).scan.odd
  exact ⟨pack_channel H q n other hl hr hne, by omega, trivial⟩

def encoding : Encoding H q n (program H q n other) where
  pack := pack q
  unpack := unpack q n
  valid _ _ _ _ := trivial
  labels := labels H q n other
  read := read H q n other
  top l h := congrArg (List.map Scan.picks) (roundtrip H q n l h)
  bottom l h := congrArg (List.map Scan.copies) (roundtrip H q n l h)
  even := encoding_even H q n other
  odd := encoding_odd H q n other
  noTop x y h := by
    apply Realize.top_independent
    apply unpack_top q n 1 (by decide)
    intro j hj
    apply Classical.byContradiction
    intro hn
    have := (h j hn).2.1
    omega
  noBottom x y h := by
    apply Realize.bottom_independent
    apply unpack_bottom q n 1 (by decide)
    intro j hj
    apply Classical.byContradiction
    intro hn
    have := (h j hn).2.1
    have := (program H q n other).scan.odd
    omega

theorem word_iff_zigzag (hq : 0 < q) (u v : Words.Word) (hu : Words.Valid q H none u)
    (hv : Words.Valid q H none v) (lu : u.length = n) (lv : v.length = n) :
    Relation.ReflTransGen (Words.Change q H) u v ↔
      Zigzag.Walk (Zigzag.Arc (program H q n other).scan)
        ((encoding H q n other).start u) ((encoding H q n other).start v) :=
  (encoding H q n other).word_iff_zigzag hq u v hu hv lu lv


/-- Quadratic in n for a fixed alphabet. -/
def bound : Int := Layout.radius q (n+1 : Int) (6*q*(Layout.count q n+1))

theorem bound_nonneg : 0 ≤ bound q n := by
  have hc := count_two q n
  have hm := Int.mul_nonneg (show 0 ≤ 6*(q:Int) by omega)
    (show 0 ≤ Layout.count q n+1 by omega)
  unfold bound Layout.radius
  have := Int.mul_nonneg (show 0 ≤ (n:Int)+1 by omega)
    (show 0 ≤ 6*(q:Int)*(Layout.count q n+1)+3*q by omega)
  omega

/-- All labels, including the second choice in every forced channel. -/
theorem small (hq : 0 < q) (j : Int) (hj : Zigzag.Channel (program H q n other).scan j)
    (s : Bool) : Layout.Small (bound q n) ((program H q n other).table j s) := by
  let x : Tape := fun _ => s
  have h : (program H q n other).table j s ∈ Layout.labels H q (unpack q n x) := by
    rw [← read H q n other]
    exact List.mem_map.mpr ⟨j,Score.mem_indices.mpr hj,rfl⟩
  have hb := Layout.labels_small H q (unpack q n x) hq _ h
  rw [show (unpack q n x).length = n from unpack_length q x n 1] at hb
  exact hb

/-- Penalty scale D, cubic in n for fixed q. -/
def budget : Int := 2 + (Layout.count q n + 1) * bound q n

theorem budget_two : 2 ≤ budget q n := by
  have := count_two q n
  have := Int.mul_nonneg (show 0 ≤ Layout.count q n + 1 by omega) (bound_nonneg q n)
  unfold budget
  omega

end Mobile.Compile
