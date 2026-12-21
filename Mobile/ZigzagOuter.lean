module
public import Mobile.Bandwidth

@[expose] public section
/-!
# Outerplane order for the zigzag (§3.3)

Read signed positions in increasing order and close up cyclically. The
positive half comprises even centres and the channels joining them; the
negative half traverses the other row in reverse order. A forced channel
simply skips the three positions for its absent vertices. We prove that
the order has no alternating edge endpoints and every weighted edge
occupies consecutive positions.
-/

namespace Mobile.Bandwidth

open Slot

/-- The gap between centres in one row is six. Distances from zero
increase by one in the order T, R₀, P₀, R₁, L₁, L₀, T. -/
def distance (v : Cell) : Int :=
  3*(v.1 : Int) + match v.2 with
    | centre | r1 => 5
    | r0 => 3
    | p0 => 4
    | l1 => 6
    | l0 => 7

def upper (v : Cell) : Bool :=
  if v.2 = centre then v.1 % 2 == 0 else v.1 % 2 == 1

def pos (v : Cell) : Int :=
  if upper v then distance v else -distance v

theorem positive (v : Cell) : 0 < distance v := by
  rcases v with ⟨j,s⟩
  cases s <;> simp only [distance] <;> omega

theorem pos_unique {v w : Cell} (eq : pos v = pos w) : v = w := by
  have hv := positive v
  have hw := positive w
  have sign : upper v = upper w := by
    unfold pos at eq
    cases a : upper v <;> cases b : upper w <;> simp [a,b] at eq ⊢ <;> omega
  have same : distance v = distance w := by
    unfold pos at eq
    rw [sign] at eq
    split at eq <;> omega
  have signIff : upper v = true ↔ upper w = true := by rw [sign]
  clear eq hv hw
  rcases v with ⟨i,s⟩
  rcases w with ⟨j,t⟩
  cases s <;> cases t <;> simp [upper,distance] at * <;> omega

/-- Weighted edges in their left-to-right arm order or the reverse. -/
inductive Arm : Cell → Cell → Prop where
  | left (j : Nat) : Arm (j,centre) (j+1,r0)
  | right (j : Nat) : Arm (j,l0) (j+1,centre)
  | lowerR (j : Nat) : Arm (j,r0) (j,p0)
  | upperR (j : Nat) : Arm (j,p0) (j,r1)
  | upperL (j : Nat) : Arm (j,l0) (j,l1)

theorem arm_edge {v w} (arm : Arm v w) : Edge v w := by
  cases arm <;> constructor

theorem arm_boundary {v w} (e : Arm v w) :
    pos v + 1 = pos w ∨ pos w + 1 = pos v := by
  cases e <;> simp [pos, upper, distance]
  all_goals repeat' split
  all_goals omega

/-- The right and left slots of a binary channel occupy five consecutive
sites k,...,k+4 in increasing distance from zero. The non-boundary edges
in one channel are nested. -/
def Inner (a b : Int) :=
  ∃ k : Int, 0 < k ∧ k % 6 = 0 ∧
    ((a = k ∧ b = k+4) ∨ (a = k+1 ∧ b = k+4) ∨ (a = k+1 ∧ b = k+3))

/-- Lower-row blocks have a different residue class after reflection. -/
def Lower (a b : Int) :=
  ∃ k : Int, 0 < k ∧ k % 6 = 3 ∧
    ((a = -k-4 ∧ b = -k) ∨ (a = -k-4 ∧ b = -k-1) ∨ (a = -k-3 ∧ b = -k-1))

def Shape (a b : Int) :=
  b = a+1 ∨
  (a < 0 ∧ 0 < b ∧ a % 6 = 4 ∧ b % 6 = 5 ∧ (a+b = 3 ∨ a+b = -3)) ∨
  Inner a b ∨ Lower a b

theorem shape_arm {v w} (arm : Arm v w) :
    Shape (pos v) (pos w) ∨ Shape (pos w) (pos v) := by
  rcases arm_boundary arm with eq | eq
  · exact .inl (.inl eq.symm)
  · exact .inr (.inl eq.symm)

theorem shape_edge {v w} (e : Edge v w) :
    Shape (pos v) (pos w) ∨ Shape (pos w) (pos v) := by
  cases e with
  | left _ => exact shape_arm (.left _)
  | right _ => exact shape_arm (.right _)
  | lowerR _ => exact shape_arm (.lowerR _)
  | upperR _ => exact shape_arm (.upperR _)
  | upperL _ => exact shape_arm (.upperL _)
  | match1 j =>
    simp [pos,upper,distance]
    split <;> first | left; left; omega | right; left; omega
  | zig j =>
    simp [pos,upper,distance]
    split <;> split
    all_goals first | omega | left; right; left; omega | right; right; left; omega
  | match0 j | write0 j | write1 j =>
    simp [pos,upper,distance]
    split
    · left; right; right; left
      exact ⟨3*(j : Int)+3,by omega⟩
    · right; right; right; right
      exact ⟨3*(j : Int)+3,by omega⟩

theorem Shape.lt {a b} (e : Shape a b) : a < b := by
  rcases e with unit | zig | ⟨k,inner⟩ | ⟨k,lower⟩ <;> omega

theorem Shape.nested {a b c d} (e : Shape a b) (f : Shape c d) :
    ¬ (a < c ∧ c < b ∧ b < d) := by
  intro alt
  rcases e with unit | zig | ⟨k,inner⟩ | ⟨k,lower⟩ <;>
    rcases f with unit' | zig' | ⟨l,inner'⟩ | ⟨l,lower'⟩ <;> omega

theorem shape_sorted {v w} (e : Edge v w ∨ Edge w v) (lt : pos v < pos w) :
    Shape (pos v) (pos w) := by
  have s : Shape (pos v) (pos w) ∨ Shape (pos w) (pos v) :=
    e.elim shape_edge (fun f => (shape_edge f).symm)
  exact s.resolve_right (fun f => absurd f.lt (by omega))

variable {types : List Bool} {v w p q : Cell}

/-- The two edges may be exchanged or reversed, so this strict inequality
test rules out all crossings of disjoint edges. -/
theorem noncrossing (e : Adj types v w) (f : Adj types p q) :
    ¬ (pos v < pos p ∧ pos p < pos w ∧ pos w < pos q) := by
  intro alt
  exact (shape_sorted e.2.2 (by omega)).nested (shape_sorted f.2.2 (by omega)) alt

def Weighted (types : List Bool) (v w : Cell) :=
  valid types v ∧ valid types w ∧ (Arm v w ∨ Arm w v)

theorem weighted_adj (e : Weighted types v w) : Adj types v w :=
  ⟨e.1,e.2.1, e.2.2.imp arm_edge arm_edge⟩

theorem weighted_boundary (e : Weighted types v w) :
    pos v + 1 = pos w ∨ pos w + 1 = pos v :=
  e.2.2.elim arm_boundary (fun f => (arm_boundary f).symm)

/-- Cyclic-order criterion, allowing unused integer positions. -/
def OuterCertificate (types : List Bool) (order : Cell → Int) :=
  (∀ a b, valid types a → valid types b → order a = order b → a = b) ∧
  (∀ a b c d, Adj types a b → Adj types c d →
    ¬(order a < order c ∧ order c < order b ∧ order b < order d)) ∧
  (∀ a b, Weighted types a b → order a + 1 = order b ∨ order b + 1 = order a)

theorem outerplane (types : List Bool) : OuterCertificate types pos :=
  ⟨fun _ _ _ _ => pos_unique, fun _ _ _ _ => noncrossing, fun _ _ => weighted_boundary⟩

/-! ## The weighted components

For a fixed anchor, the depth order is
L₁, L₀, centre, R₀, P₀, R₁. Only the ends may be truncated.
-/

def anchor (v : Cell) : Int :=
  match v.2 with
  | centre => v.1
  | l0 | l1 => (v.1 : Int) + 1
  | _ => (v.1 : Int) - 1

def depth (v : Cell) : Int :=
  match v.2 with
  | l1 => -2
  | l0 => -1
  | centre => 0
  | r0 => 1
  | p0 => 2
  | r1 => 3

theorem path_injection (root : anchor v = anchor w) (level : depth v = depth w) :
    v = w := by
  rcases v with ⟨i,s⟩
  rcases w with ⟨j,t⟩
  cases s <;> cases t <;> simp [anchor,depth] at * <;> omega

theorem arm_depth (f : Arm v w) : anchor v = anchor w ∧
    (depth v + 1 = depth w ∨ depth w + 1 = depth v) := by
  cases f <;> simp [anchor,depth] <;> omega

theorem depth_arm (root : anchor v = anchor w) (level : depth v + 1 = depth w) :
    Arm v w ∨ Arm w v := by
  rcases v with ⟨i,s⟩
  rcases w with ⟨j,t⟩
  cases s <;> cases t <;> simp [anchor,depth] at *
  · rw [show j = i+1 by omega]
    exact .inl (.left _)
  · rw [show j = i by omega]
    exact .inl (.lowerR _)
  · rw [show j = i by omega]
    exact .inl (.upperR _)
  · rw [show j = i by omega]
    exact .inr (.upperL _)
  · rw [show j = i+1 by omega]
    exact .inl (.right _)

theorem weighted_iff (hv : valid types v) (hw : valid types w) :
    Weighted types v w ↔ anchor v = anchor w ∧
      (depth v + 1 = depth w ∨ depth w + 1 = depth v) := by
  constructor
  · rintro ⟨_,_,a|a⟩
    · exact arm_depth a
    · have h := arm_depth a
      exact ⟨h.1.symm,h.2.symm⟩
  · rintro ⟨root,level⟩
    exact ⟨hv,hw,level.elim (depth_arm root) (fun f => (depth_arm root.symm f).symm)⟩

theorem valid_anchor (hv : valid types v) :
    0 ≤ anchor v ∧ anchor v ≤ (types.length : Int)+1 := by
  rcases v with ⟨i,s⟩
  cases s <;> simp [anchor,valid,present,interior] at * <;> omega

theorem no_holes (hv : valid types v) {k : Int}
    (inside : (0 ≤ k ∧ k ≤ depth v) ∨ (depth v ≤ k ∧ k ≤ 0)) :
    ∃ z, valid types z ∧ anchor z = anchor v ∧ depth z = k := by
  by_cases same : k = depth v
  · exact ⟨v,hv,rfl,same.symm⟩
  by_cases zero : k = 0
  · have := valid_anchor hv
    refine ⟨((anchor v).toNat, centre),⟨?_,trivial⟩,?_,zero.symm⟩
    · simp only; omega
    · simp [anchor] at *; omega
  rcases v with ⟨i,s⟩
  cases s <;> simp only [depth] at * <;> try omega
  case p0 =>
    exact ⟨(i,r0),⟨hv.1,hv.2.1⟩,rfl,by simp; omega⟩
  case r1 =>
    by_cases h : k = 1
    · exact ⟨(i,r0),⟨hv.1,hv.2.1⟩,rfl,h.symm⟩
    · exact ⟨(i,p0),⟨hv.1,hv.2⟩,rfl,by simp; omega⟩
  case l1 =>
    exact ⟨(i,l0),⟨hv.1,hv.2.1⟩,rfl,by simp; omega⟩

/-- Each weighted component is embedded isomorphically as an interval
of the integer line, and no weighted edge joins distinct anchors. -/
theorem weighted_paths (types : List Bool) :
    (∀ a b, anchor a = anchor b → depth a = depth b → a = b) ∧
    (∀ a b, valid types a → valid types b →
      (Weighted types a b ↔ anchor a = anchor b ∧
        (depth a + 1 = depth b ∨ depth b + 1 = depth a))) ∧
    (∀ a b, valid types a → valid types b → anchor a = anchor b →
      ∀ k, depth a ≤ k → k ≤ depth b →
      ∃ z, valid types z ∧ anchor z = anchor a ∧ depth z = k) := by
  refine ⟨fun _ _ => path_injection, fun _ _ => weighted_iff, ?_⟩
  intro a b ha hb eq k below above
  by_cases h : k ≤ 0
  · exact no_holes ha (.inr ⟨below,h⟩)
  · rw [eq]
    exact no_holes hb (.inl ⟨by omega,above⟩)

end Mobile.Bandwidth
