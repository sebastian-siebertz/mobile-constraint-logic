module
public import Mobile.Zigzag
public import Mobile.Layout

@[expose] public section

/-!
# From list scores to zigzag tests

The alphabet and choice of bits enter only via a function assigning a
label to each selected symbol. 'success_iff' uses the one-based channel
numbering of the zigzag, reading the right label strictly before the
current channel and the left label from there on. 'Program.scan' builds
the corresponding instance of the zigzag transition system.
-/

namespace Mobile.Score
open Mobile.Scan

/-- All indices from 1 to m, inclusive. -/
def indices (m : Nat) : List Int := (List.range m).map fun i : Nat => (i:Int)+1

theorem mem_indices {m : Nat} {j : Int} :
    j ∈ indices m ↔ 0 < j ∧ j < (m:Int)+1 := by
  simp only [indices,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  · intro h
    exact ⟨(j-1).toNat,by omega,by omega⟩

theorem increasing (m : Nat) : (indices m).Pairwise (· < ·) := by
  induction m with
  | zero => simp [indices]
  | succ m ih =>
    rw [show indices (m+1) = indices m ++ [(m:Int)+1] by simp [indices,List.range_succ]]
    refine List.pairwise_append.mpr ⟨ih,by simp,?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    exact hb.symm ▸ (mem_indices.mp ha).2

variable (m : Nat) (f : Int → Label)

/-- The external channel score, without the marker penalty. -/
def external (j : Int) : Int :=
  1 + ((indices m).map fun k => if k < j then (f k).r else (f k).l).sum

private theorem sum_total (xs : List Int) (g : Label → Int) :
    (xs.map (fun k => g (f k))).sum = total g (xs.map f) := by
  induction xs with
  | nil => simp [total]
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,total,ih]

private theorem at_split {l r : List Int} {j : Int} (he : indices m = l ++ r)
    (hl : ∀ i ∈ l, i < j) (hr : ∀ i ∈ r, j ≤ i) :
    external m f j = 1 + total Label.r (l.map f) + total Label.l (r.map f) := by
  let g := fun k => if k < j then (f k).r else (f k).l
  have a : l.map g = l.map (fun k => (f k).r) := by
    apply List.map_congr_left
    intro k hk
    simp [g,hl k hk]
  have b : r.map g = r.map (fun k => (f k).l) := by
    apply List.map_congr_left
    intro k hk
    simp [g,Int.not_lt.mpr (hr k hk)]
  change 1 + ((indices m).map g).sum = _
  rw [he,List.map_append,List.sum_append,a,b,sum_total f l Label.r,
    sum_total f r Label.l, Int.add_assoc]

theorem initial :
    external m f 1 = 1 + total Label.l ((indices m).map f) := by
  have h := at_split m f (l := []) (r := indices m) (j := 1) rfl
    (by simp) (fun _ hi => (mem_indices.mp hi).1)
  simpa [total] using h

theorem before {j : Int} {l r : List Int} (he : indices m = l ++ j :: r) :
    external m f j = 1 + total Label.r (l.map f) + total Label.l (f j :: r.map f) := by
  have hs := increasing m
  rw [he,List.pairwise_append] at hs
  have h := (List.pairwise_cons.mp hs.2.1).1
  apply at_split m f he
  · exact fun i hi => hs.2.2 i hi j List.mem_cons_self
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|hr
    · exact Int.le_refl _
    · exact Int.le_of_lt (h i hr)

/-- The increment after test j is the difference of the two labels. -/
theorem step {j : Int} (hj : 0 < j ∧ j < (m:Int)+1) :
    external m f (j+1) = external m f j + (f j).step := by
  obtain ⟨l,r,he⟩ := List.mem_iff_append.mp (mem_indices.mpr hj)
  have hs := increasing m
  rw [he,List.pairwise_append] at hs
  have h := (List.pairwise_cons.mp hs.2.1).1
  have he' : indices m = (l ++ [j]) ++ r := by simp [he]
  rw [before m f he, at_split m f he']
  · simp [total_append,total,Label.step]; omega
  · intro i hi
    rcases List.mem_append.mp hi with hl|hj'
    · have := hs.2.2 i hl j List.mem_cons_self; omega
    · rw [List.mem_singleton] at hj'; omega
  · intro i hi
    have := h i hi
    omega

/-- Exactly the same tests, whether indexed by list splits or by channels. -/
theorem success_iff :
    success ((indices m).map f) ↔
      ∀ j, 0 < j ∧ j < (m:Int)+1 → (f j).f ≤ external m f j := by
  constructor
  · intro h j hj
    obtain ⟨l,r,he⟩ := List.mem_iff_append.mp (mem_indices.mpr hj)
    rw [before m f he]
    exact h _ _ _ (by simp [he])
  · intro h l x r e
    obtain ⟨u,v,he,hu,hv⟩ := List.map_eq_append_iff.mp e
    obtain ⟨j,w,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp hv
    have hj : j ∈ indices m := by simp [he]
    rw [← hu,← before m f he]
    exact h j (mem_indices.mp hj)


/-- The selected symbols may be supplied separately from the index
range and from the transition system for the agent. -/
theorem pass_iff_success (S : Zigzag.Scan) (x : Zigzag.Bits)
    (len : S.last = (m:Int)+1)
    (th : ∀ j, Zigzag.Channel S j → S.threshold j (x j) = (f j).f)
    (sc : ∀ j, Zigzag.Channel S j → S.score x j = external m f j) :
    Zigzag.Pass S x ↔ success ((indices m).map f) := by
  rw [success_iff]
  have eq (j : Int) : Zigzag.Channel S j ↔ 0 < j ∧ j < (m:Int)+1 := by
    simp [Zigzag.Channel,len]
  constructor
  · intro h j hj
    have hc := (eq j).mpr hj
    rw [← th j hc, ← sc j hc]
    exact h j hc
  · intro h j hj
    rw [th j hj, sc j hj]
    exact h j ((eq j).mp hj)

/-- Fixed one-based table for the two possible settings of each channel.
For a forced channel both settings may use the same label. The permissions
away from the tested cut are unrestricted by the score argument. -/
structure Program where
  length : Nat
  two : 2 ≤ length
  even : length % 2 = 0
  table : Int → Bool → Label
  mono : ∀ j, (table j false).f ≤ (table j true).f
  mutableBit : Int → Prop
  other : Int → Int → Bool → Zigzag.Tape → Prop

namespace Program

variable (P : Program) (x : Zigzag.Bits)

def chosen (k : Int) := P.table k (x k)

def scan : Zigzag.Scan where
  last := (P.length:Int)+1
  length := by have := P.two; omega
  odd := by have := P.even; omega
  mutableBit := P.mutableBit
  score y := external P.length (P.chosen y)
  threshold j b := (P.table j b).f
  mono := P.mono
  other := P.other

theorem pass_iff :
    Zigzag.Pass P.scan x ↔ success ((indices P.length).map (P.chosen x)) :=
  pass_iff_success _ (P.chosen x) P.scan x rfl (fun _ _ => rfl) (fun _ _ => rfl)

/-- At either adjacent pair of anchors the selected label exposed on each
arm has total contribution (including one) equal to the canonical score. -/
theorem score_at_cut {h i j : Int} (cut : (i = j-1 ∧ h = j) ∨ (i = j ∧ h = j-1)) :
    1 + ((indices P.length).map (fun k => if k < (if k % 2 = h % 2 then i else h)
      then (P.table k (x k)).r else (P.table k (x k)).l)).sum = P.scan.score x j :=
  Zigzag.sum_at_cut cut (fun k b => (P.table k b).l) (fun k b => (P.table k b).r)
    x (indices P.length)

theorem score_step {j : Int} (hj : Zigzag.Channel P.scan j) :
    P.scan.score x (j+1) = P.scan.score x j +
      ((P.table j (x j)).r - (P.table j (x j)).l) :=
  step P.length (P.chosen x) hj

/-- If the selected labels are those of a compiled layout, the zigzag
guard checks precisely the word/copy predicate. -/
theorem pass_iff_cross (H : Words.Digraph) [DecidableRel H] (q : Nat)
    (xs : List Layout.Bits) (hq : 0 < q)
    (h : (indices P.length).map (P.chosen x) = Layout.labels H q xs) :
    Zigzag.Pass P.scan x ↔
      Words.Cross q H ((Layout.layout H q none xs).map picks)
        ((Layout.layout H q none xs).map copies) := by
  rw [pass_iff,h,Layout.correctness H q xs hq]

end Program

/-- The 'skip' threshold is the lower of the two thresholds at a bit
position. Here the symbols are a chosen record, a chosen copy, or zero. -/
theorem threshold_mono (N M : Int) (hn : 0 ≤ N) (hm : 0 ≤ M) (x : Test)
    (hx : match x with
      | .pick a _ => 0 ≤ a
      | .copy d => 0 ≤ d
      | .skip => True) :
    threshold N M .skip ≤ threshold N M x := by
  cases x with
  | pick a w =>
    have := Int.mul_nonneg (show 0 ≤ 3*N by omega) (show 0 ≤ a from hx)
    simp only [threshold]
    omega
  | copy d =>
    have := Int.mul_nonneg (show 0 ≤ 3*N by omega) (show 0 ≤ d from hx)
    have := Int.mul_nonneg hn hm
    simp only [threshold]
    omega
  | skip => exact Int.le_refl _

end Mobile.Score
