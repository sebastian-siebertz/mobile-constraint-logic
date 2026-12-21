module
public import Mobile.Encoding

@[expose] public section

/-!
# Numbering the binary channels

Each block starts with the opening pair. For every target d there are
q record pairs, in decreasing order of predecessor, then the copy pair.
The first channel in a record pair and second in a copy pair carry the
chosen bits. We index even unused slots, making both directions total.
-/

namespace Mobile.Compile

abbrev Tape := Zigzag.Bits

variable (q : Nat)

def width : Int := 2 + 2 * q * ((q:Int)+1)
def startAt (base d : Int) := base + 2 + 2 * d * ((q:Int)+1)
def upperIndex (base a d : Int) := startAt q base d + 2 * ((q:Int)-1-a)
def lowerIndex (base d : Int) := startAt q base d + 2*q + 1

/-- Raw bits live on all integers, but only indices in each block feed
its slot tests. -/
def decode (base : Int) (x : Tape) : Layout.Bits where
  upper a d := x (upperIndex q base a d)
  lower d := x (lowerIndex q base d)

def unpackFrom (x : Tape) : Nat → Int → Blocks
  | 0, _ => []
  | n+1, base => decode q base x :: unpackFrom x n (base + width q)

def unpack (n : Nat) (x : Tape) : Blocks := unpackFrom q x n 1

theorem unpack_length (x : Tape) (n : Nat) (base : Int) :
    (unpackFrom q x n base).length = n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih => simp [unpackFrom, ih]

/-- At offset i within one block, output a raw data bit. Values assigned
to unused positions do not affect either choice of their identical labels. -/
def bit (z : Layout.Bits) (i : Int) : Bool :=
  let d := ((i-2)/2) / ((q:Int)+1)
  let a := (q:Int)-1-((i-2)/2) % ((q:Int)+1)
  if i % 2 = 0 then z.upper a d else z.lower d

def packFrom : Blocks → Int → Tape
  | [], _, _ => false
  | b::bs, base, j =>
    if j < base then false
    else if j < base + width q then bit q b (j - base)
    else packFrom bs (base + width q) j

def pack (bs : Blocks) := packFrom q bs 1

theorem width_pos : 0 < width q := by
  have := Int.mul_nonneg (show 0 ≤ 2*(q:Int) by omega) (show 0 ≤ (q:Int)+1 by omega)
  unfold width; omega

theorem width_even : width q % 2 = 0 := by
  unfold width
  rw [Int.mul_assoc]
  omega

theorem parity_upper (base a d : Int) : upperIndex q base a d % 2 = base % 2 := by
  unfold upperIndex startAt
  rw [Int.mul_assoc]
  omega

theorem parity_lower (base d : Int) : lowerIndex q base d % 2 = (base + 1) % 2 := by
  unfold lowerIndex startAt
  rw [Int.mul_assoc]
  omega

private theorem slot_bound (base d : Int) (hd : 0 ≤ d) (hd' : d < q) :
    base + 2 ≤ startAt q base d ∧ startAt q base d + 2*q + 1 < base + width q := by
  have h := Int.mul_nonneg (show 0 ≤ 2*d by omega) (show 0 ≤ (q:Int)+1 by omega)
  have := Int.mul_le_mul_of_nonneg_right (show 2*d+2 ≤ 2*(q:Int) by omega)
    (show 0 ≤ (q:Int)+1 by omega)
  rw [Int.add_mul] at this
  unfold startAt width
  omega

theorem upper_bound (base a d : Int) (ha : 0 ≤ a) (ha' : a < q)
    (hd : 0 ≤ d) (hd' : d < q) :
    base ≤ upperIndex q base a d ∧ upperIndex q base a d < base + width q := by
  have := slot_bound q base d hd hd'
  unfold upperIndex
  omega

theorem lower_bound (base d : Int) (hd : 0 ≤ d) (hd' : d < q) :
    base ≤ lowerIndex q base d ∧ lowerIndex q base d < base + width q := by
  have := slot_bound q base d hd hd'
  unfold lowerIndex
  omega

theorem bit_upper (z : Layout.Bits) (base a d : Int) (ha : 0 ≤ a) (ha' : a < q) :
    bit q z (upperIndex q base a d - base) = z.upper a d := by
  let i := upperIndex q base a d - base
  have h : (i-2)/2 / ((q:Int)+1) = d ∧
      (i-2)/2 % ((q:Int)+1) = (q:Int)-1-a := by
    apply (Int.ediv_emod_unique (by omega)).mpr
    unfold i upperIndex startAt
    rw [Int.mul_assoc, Int.mul_comm d]
    omega
  have hp := parity_upper q base a d
  change bit q z i = _
  simp only [bit, h.1, h.2, show i % 2 = 0 by unfold i; omega, ite_true]
  rw [show (q:Int)-1-((q:Int)-1-a) = a by omega]

theorem bit_lower (z : Layout.Bits) (base d : Int) :
    bit q z (lowerIndex q base d - base) = z.lower d := by
  let i := lowerIndex q base d - base
  have h : (i-2)/2 / ((q:Int)+1) = d ∧ (i-2)/2 % ((q:Int)+1) = (q:Int) := by
    apply (Int.ediv_emod_unique (by omega)).mpr
    unfold i lowerIndex startAt
    rw [Int.mul_assoc, Int.mul_comm d]
    omega
  have hp := parity_lower q base d
  change bit q z i = _
  simp only [bit, h.1, show i % 2 ≠ 0 by unfold i; omega, ite_false]


/-- Only coordinates in the alphabet can be observed by a layout. -/
structure Same (a b : Layout.Bits) : Prop where
  upper : ∀ i d : Int, 0 ≤ i → i < q → 0 ≤ d → d < q → a.upper i d = b.upper i d
  lower : ∀ d : Int, 0 ≤ d → d < q → a.lower d = b.lower d

theorem decode_pack (z : Layout.Bits) (bs : Blocks) (base : Int) :
    Same q (decode q base (packFrom q (z::bs) base)) z where
  upper := by
    intro i d hi hi' hd hd'
    have h := upper_bound q base i d hi hi' hd hd'
    simp [decode, packFrom, Int.not_lt.mpr h.1, h.2, bit_upper q z base i d hi hi']
  lower := by
    intro d hd hd'
    have h := lower_bound q base d hd hd'
    simp [decode,packFrom,Int.not_lt.mpr h.1,h.2,bit_lower]

variable (H : Words.Digraph) [DecidableRel H]

private theorem records_eq {a b : Layout.Bits} (h : Same q a b) (p : Option Int)
    (k : Nat) (d : Int) (t : Scan.Block) (hk : k ≤ q) (hd : 0 ≤ d) (hd' : d < q) :
    Layout.records H p a d t k = Layout.records H p b d t k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Layout.records,Layout.records,ih (by omega),h.upper k d (by omega) (by omega) hd hd']

private theorem body_eq {a b : Layout.Bits} (h : Same q a b) (p : Option Int)
    (k : Nat) (hk : k ≤ q) :
    Layout.body H p a q k = Layout.body H p b q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hd : 0 ≤ (q:Int)-(k+1:Int) := by omega
    have hd' : (q:Int)-(k+1:Int) < q := by omega
    simp only [Layout.body, ih (by omega), h.lower _ hd hd',
      records_eq q H h p _ _ _ (Nat.le_refl q) hd hd']

private theorem decode_eq {x y : Tape} (base : Int)
    (hx : ∀ j, base ≤ j → x j = y j) :
    Same q (decode q base x) (decode q base y) where
  upper := fun i d hi hi' hd hd' => hx _ (upper_bound q base i d hi hi' hd hd').1
  lower := fun d hd hd' => hx _ (lower_bound q base d hd hd').1

/-- The suffix of the packed tape can be read without looking at the
earlier packed blocks. -/
theorem layout_agrees {x y : Tape} (p : Option Int) (n : Nat) (base : Int)
    (hx : ∀ j, base ≤ j → x j = y j) :
    Layout.layout H q p (unpackFrom q x n base) =
    Layout.layout H q p (unpackFrom q y n base) := by
  induction n generalizing p base with
  | zero => rfl
  | succ n ih =>
    simp only [unpackFrom,Layout.layout,Layout.block]
    rw [body_eq q H (decode_eq q base hx) p q (Nat.le_refl q)]
    have := width_pos q
    rw [ih _ _ (fun j hj => hx j (by omega))]

theorem layout_roundtrip (p : Option Int) (bs : Blocks) (base : Int) :
    Layout.layout H q p (unpackFrom q (packFrom q bs base) bs.length base) =
      Layout.layout H q p bs := by
  induction bs generalizing p base with
  | nil => rfl
  | cons z bs ih =>
    simp only [List.length_cons,unpackFrom,Layout.layout]
    have h : ∀ j, base + width q ≤ j →
        packFrom q (z::bs) base j = packFrom q bs (base + width q) j := by
      intro j hj
      have := width_pos q
      simp only [packFrom,Int.not_lt.mpr hj,
        Int.not_lt.mpr (show base ≤ j by omega),ite_false]
    rw [layout_agrees q H _ _ _ h,ih]
    unfold Layout.block
    rw [body_eq q H (decode_pack q z bs base) p q (Nat.le_refl q)]

theorem unpack_top {x y : Tape} (n : Nat) (base : Int) (hp : base % 2 = 1)
    (hx : ∀ j, j % 2 = 1 → x j = y j) :
    (unpackFrom q x n base).map Layout.Bits.upper =
      (unpackFrom q y n base).map Layout.Bits.upper := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    have := width_even q
    simp only [unpackFrom,List.map_cons,ih _ (show (base + width q) % 2 = 1 by omega)]
    have h : (decode q base x).upper = (decode q base y).upper := by
      funext a d
      exact hx _ ((parity_upper q base a d).trans hp)
    rw [h]

theorem unpack_bottom {x y : Tape} (n : Nat) (base : Int) (hp : base % 2 = 1)
    (hx : ∀ j, j % 2 = 0 → x j = y j) :
    (unpackFrom q x n base).map Layout.Bits.lower =
      (unpackFrom q y n base).map Layout.Bits.lower := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    have := width_even q
    simp only [unpackFrom,List.map_cons,ih _ (show (base + width q) % 2 = 1 by omega)]
    have h : (decode q base x).lower = (decode q base y).lower := by
      funext d
      exact hx _ ((parity_lower q base d).trans (by omega))
    rw [h]


theorem pack_range (bs : Blocks) (base j : Int)
    (h : packFrom q bs base j = true) :
    base ≤ j ∧ j < base + bs.length * width q := by
  induction bs generalizing base with
  | nil => simp [packFrom] at h
  | cons z bs ih =>
    rw [packFrom] at h
    have := Int.mul_nonneg (Int.natCast_nonneg bs.length) (Int.le_of_lt (width_pos q))
    simp only [List.length_cons, Int.natCast_add, Int.cast_ofNat_Int, Int.add_mul, Int.one_mul]
    split at h
    · contradiction
    · split at h
      · omega
      · have := ih _ h
        omega

theorem pack_same_upper (l r : Blocks)
    (h : l.map Layout.Bits.upper = r.map Layout.Bits.upper)
    (base j : Int) (hp : j % 2 = base % 2) :
    packFrom q l base j = packFrom q r base j := by
  induction l generalizing r base with
  | nil => cases r <;> simp_all
  | cons x l ih =>
    cases r with
    | nil => simp at h
    | cons y r =>
      simp only [List.map_cons,List.cons.injEq] at h
      have := width_even q
      simp only [packFrom,bit,show (j-base) % 2 = 0 by omega,ite_true,h.1,
        ih r h.2 _ (show j % 2 = (base + width q) % 2 by omega)]

theorem pack_same_lower (l r : Blocks)
    (h : l.map Layout.Bits.lower = r.map Layout.Bits.lower)
    (base j : Int) (hp : j % 2 ≠ base % 2) :
    packFrom q l base j = packFrom q r base j := by
  induction l generalizing r base with
  | nil => cases r <;> simp_all
  | cons x l ih =>
    cases r with
    | nil => simp at h
    | cons y r =>
      simp only [List.map_cons,List.cons.injEq] at h
      have := width_even q
      simp only [packFrom,bit,show (j-base) % 2 ≠ 0 by omega,ite_false,h.1,
        ih r h.2 _ (show j % 2 ≠ (base + width q) % 2 by omega)]

theorem count_width (n : Nat) :
    Layout.count q n = n * width q + 2 := by
  unfold Layout.count width
  grind only

theorem count_two (n : Nat) : 2 ≤ Layout.count q n := by
  have := Int.mul_nonneg (Int.natCast_nonneg n) (Int.le_of_lt (width_pos q))
  rw [count_width]
  omega

end Mobile.Compile
