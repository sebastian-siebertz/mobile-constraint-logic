module
public import Std

@[expose] public section
/-!
# An explicit bandwidth-six ordering (§3.3)

A list of Booleans specifies the channels, with true for binary and false
for forced. The ordering has singleton blocks at the ends. For each
interior block, the index is that of its centre, *not* that of the
weighted path carrying either arm.
-/

namespace Mobile.Bandwidth

inductive Slot where
  | centre | r0 | p0 | r1 | l1 | l0
  deriving DecidableEq

abbrev Cell := Nat × Slot
open Slot

variable (types : List Bool)

def interior (j : Nat) : Bool := decide (1 ≤ j ∧ j ≤ types.length)
def binary (j : Nat) : Bool := types[j-1]?.getD false

def width (j : Nat) : Nat :=
  if interior types j then if binary types j then 6 else 3 else 1

def index (j : Nat) (s : Slot) : Nat :=
  match s with
  | .r0 => 0
  | .centre => if interior types j then 1 else 0
  | .p0 => 2
  | .r1 => 3
  | .l1 => 4
  | .l0 => width types j - 1

def present (j : Nat) (s : Slot) : Prop :=
  match s with
  | .centre => True
  | .r0 | .l0 => interior types j
  | _ => interior types j ∧ binary types j

def valid (v : Cell) : Prop :=
  v.1 ≤ types.length+1 ∧ present types v.1 v.2

def offset : Nat → Nat
  | 0 => 0
  | j+1 => offset j + width types j

def rank (v : Cell) := offset types v.1 + index types v.1 v.2

theorem index_lt {j s} (ok : present types j s) : index types j s < width types j := by
  cases s <;> simp only [present, index, width] at *
  all_goals cases a : interior types j <;> cases b : binary types j <;> simp_all

theorem index_inj {j s t} (hs : present types j s) (ht : present types j t)
    (e : index types j s = index types j t) : s = t := by
  cases s <;> cases t <;> first | rfl | skip
  all_goals simp only [present, index, width] at * <;> grind

theorem index_surj {j k} (lt : k < width types j) :
    ∃ s, present types j s ∧ index types j s = k := by
  by_cases a : interior types j = true
  · by_cases b : binary types j = true
    · simp [width, a, b] at lt
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨r0,a,rfl⟩
      · exact ⟨centre,trivial,by simp [index,a]⟩
      · exact ⟨p0,⟨a,b⟩,rfl⟩
      · exact ⟨r1,⟨a,b⟩,rfl⟩
      · exact ⟨l1,⟨a,b⟩,rfl⟩
      · exact ⟨l0,a,by simp [index,width,a,b]⟩
    · simp [width,a,b] at lt
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact ⟨r0,a,rfl⟩
      · exact ⟨centre,trivial,by simp [index,a]⟩
      · exact ⟨l0,a,by simp [index,width,a,b]⟩
  · simp [width,a] at lt
    exact ⟨centre,trivial,by simp [index,a]; omega⟩

theorem offset_mono {i j} (le : i ≤ j) : offset types i ≤ offset types j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [offset]; omega

theorem rank_block {i j s t} (hi : present types i s) (lt : i < j) :
    rank types (i,s) < rank types (j,t) := by
  have bound := offset_mono types (show i+1 ≤ j from lt)
  rw [offset] at bound
  have := index_lt types hi
  simp only [rank]
  omega

theorem rank_inj {v w} (hv : valid types v) (hw : valid types w)
    (e : rank types v = rank types w) : v = w := by
  rcases v with ⟨i,s⟩
  rcases w with ⟨j,t⟩
  by_cases a : i < j
  · exact absurd e (Nat.ne_of_lt (rank_block types hv.2 a))
  by_cases b : j < i
  · exact absurd e.symm (Nat.ne_of_lt (rank_block types hw.2 b))
  have eq : i = j := by omega
  subst j
  exact congrArg (Prod.mk i) (index_inj types hv.2 hw.2 (Nat.add_left_cancel e))

def size := offset types (types.length+2)

theorem rank_lt {v} (h : valid types v) : rank types v < size types := by
  have b := offset_mono types (show v.1+1 ≤ types.length+2 from Nat.succ_le_succ h.1)
  rw [offset] at b
  have := index_lt types h.2
  unfold rank size
  omega

theorem rank_surj {k} (lt : k < size types) : ∃ v, valid types v ∧ rank types v = k := by
  suffices ∀ n, n ≤ types.length+2 → k < offset types n →
      ∃ v, valid types v ∧ rank types v = k from this _ (Nat.le_refl _) lt
  intro n
  induction n with
  | zero => simp [offset]
  | succ n ih =>
    rw [offset]
    intro hn high
    by_cases small : k < offset types n
    · exact ih (by omega) small
    obtain ⟨s,hs,e⟩ := index_surj types
      (show k - offset types n < width types n by omega)
    refine ⟨(n,s), ⟨by simp; omega,hs⟩, ?_⟩
    simp only [rank]
    omega

/-- Each edge listed once. For the arm edges, the index is that of the
leftmost block containing an endpoint. -/
inductive Edge : Cell → Cell → Prop where
  | zig (j : Nat) : Edge (j,centre) (j+1,centre)
  | left (j : Nat) : Edge (j,centre) (j+1,r0)
  | right (j : Nat) : Edge (j,l0) (j+1,centre)
  | lowerR (j : Nat) : Edge (j,r0) (j,p0)
  | upperR (j : Nat) : Edge (j,p0) (j,r1)
  | upperL (j : Nat) : Edge (j,l0) (j,l1)
  | match0 (j : Nat) : Edge (j,r0) (j,l0)
  | match1 (j : Nat) : Edge (j,r1) (j,l1)
  | write0 (j : Nat) : Edge (j,p0) (j,l0)
  | write1 (j : Nat) : Edge (j,p0) (j,l1)

def Adj (v w : Cell) :=
  valid types v ∧ valid types w ∧ (Edge v w ∨ Edge w v)

theorem width_bounds (j : Nat) :
    1 ≤ width types j ∧ width types j ≤ 6 ∧
    width types j - index types j centre ≤ 5 ∧ index types j centre ≤ 1 := by
  simp only [index, width]
  split <;> first | decide | split <;> decide

theorem block_span {j s t} (hs : valid types (j,s)) (ht : valid types (j,t)) :
    rank types (j,s) ≤ rank types (j,t)+5 ∧ rank types (j,t) ≤ rank types (j,s)+5 := by
  have a : index types j s < width types j := index_lt types hs.2
  have b : index types j t < width types j := index_lt types ht.2
  have := width_bounds types j
  simp only [rank]
  omega

theorem span {v w} (hv : valid types v) (hw : valid types w) (e : Edge v w) :
    rank types v ≤ rank types w + 6 ∧ rank types w ≤ rank types v + 6 := by
  cases e with
  | zig j | left j | right j =>
    have h := width_bounds types j
    have h' := width_bounds types (j+1)
    have h0 : index types (j+1) r0 = 0 := rfl
    have h1 : index types j l0 = width types j - 1 := rfl
    simp only [rank,offset]
    omega
  | _ => have h := block_span types hv hw; omega

/-- Bijection onto the initial interval of natural numbers. -/
def ordering : {v // valid types v} → Fin (size types) :=
  fun v => ⟨rank types v.val,rank_lt types v.property⟩

theorem bandwidth_six :
    (∀ a b, ordering types a = ordering types b → a = b) ∧
    (∀ k, ∃ a, ordering types a = k) ∧
    (∀ a b, Adj types a.val b.val →
      (ordering types a).val ≤ (ordering types b).val + 6) := by
  refine ⟨?_,?_,?_⟩
  · intro a b eq
    exact Subtype.ext (rank_inj types a.property b.property (congrArg Fin.val eq))
  · intro k
    obtain ⟨v,hv,eq⟩ := rank_surj types k.isLt
    exact ⟨⟨v,hv⟩, Fin.ext eq⟩
  · rintro a b ⟨ha,hb,e|e⟩
    · exact (span types ha hb e).1
    · exact (span types hb ha e).2

end Mobile.Bandwidth
