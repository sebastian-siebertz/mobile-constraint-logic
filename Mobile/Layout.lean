module
public import Mobile.Words

@[expose] public section
/-!
# An explicit fixed-alphabet layout for the binary scan

A block has q(q+1) positions before the alternating padding. Forbidden
record positions are forced skips, so the layout is independent of the
graph and the choices of bits. 'Bits' specifies the symbol at each possible
slot before masking these forbidden positions.
-/

namespace Mobile.Layout

open Mobile.Scan Mobile.Scan.Test Mobile.Words

structure Bits where
  upper : Int → Int → Bool
  lower : Int → Bool

def legal (H : Digraph) (p : Option Int) (a w : Int) :=
  match p with
  | none => a = 0
  | some _ => H a w

/-- Auxiliary invariant on a suffix being built from right to left. -/
private structure Suffix (q : Nat) (H : Digraph) (p : Option Int) (k : Int) (t : Block) where
  ord : Ordered q t
  picks_ge : ∀ a w, (a,w) ∈ picks t → k ≤ w
  copies_ge : ∀ d ∈ copies t, k ≤ d
  allowed : ∀ a w, (a,w) ∈ picks t → legal H p a w

variable {q : Nat} {H : Digraph} {p : Option Int} {d : Int} {t : Block}

private theorem add_skip (h : Suffix q H p d t) : Suffix q H p d (skip :: t) where
  picks_ge := h.picks_ge
  copies_ge := h.copies_ge
  allowed := h.allowed
  ord := {
    bounds := h.ord.bounds
    cb := h.ord.cb
    increasing := h.ord.increasing
    order := by
      intro l c r e
      cases l with
      | nil => simp at e
      | cons x l =>
        simp at e
        rw [← e.1, picks]
        exact h.ord.order l c r e.2
  }

private theorem copy_middle (l r : Block) (c : Int) :
    c ∈ copies (l ++ copy c :: r) := by
  induction l with
  | nil => simp [copies]
  | cons x l ih => cases x <;> simp [copies, ih]

private theorem add_pick (h : Suffix q H p d t) {a : Int}
    (h₁ : 0 ≤ a) (h₂ : a < q) (h₃ : 0 ≤ d) (h₄ : d < q) (h₅ : legal H p a d) :
    Suffix q H p d (pick a d :: t) where
  copies_ge := h.copies_ge
  picks_ge := by
    intro b w hw
    simp [picks] at hw
    rcases hw with ⟨_,rfl⟩|hw
    · exact Int.le_refl _
    · exact h.picks_ge b w hw
  allowed := by
    intro b w hw
    simp [picks] at hw
    rcases hw with ⟨rfl,rfl⟩|hw
    · exact h₅
    · exact h.allowed b w hw
  ord := {
    bounds := by
      intro b w hw
      simp [picks] at hw
      rcases hw with ⟨rfl,rfl⟩|hw
      · exact ⟨h₁,h₂,h₃,h₄⟩
      · exact h.ord.bounds b w hw
    cb := h.ord.cb
    increasing := h.ord.increasing
    order := by
      intro l c r e
      cases l with
      | nil => simp at e
      | cons x l =>
        simp at e
        rw [← e.1, picks]
        have h' := h.ord.order l c r e.2
        refine ⟨?_, h'.2⟩
        intro b w hw
        simp at hw
        rcases hw with ⟨_,rfl⟩|hw
        · apply h.copies_ge
          rw [e.2]
          exact copy_middle l r c
        · exact h'.1 b w hw
  }

private theorem add_copy (h : Suffix q H p (d+1) t)
    (h₁ : 0 ≤ d) (h₂ : d < q) : Suffix q H p d (copy d :: t) where
  picks_ge := fun a w hw => by have := h.picks_ge a w hw; omega
  copies_ge := by
    intro c hc
    simp [copies] at hc
    rcases hc with rfl|hc
    · exact Int.le_refl _
    · have := h.copies_ge c hc; omega
  allowed := h.allowed
  ord := {
    bounds := h.ord.bounds
    cb := by
      intro c hc
      simp [copies] at hc
      rcases hc with rfl|hc
      · exact ⟨h₁,h₂⟩
      · exact h.ord.cb c hc
    increasing := List.pairwise_cons.mpr
      ⟨fun c hc => by have := h.copies_ge c hc; omega, h.ord.increasing⟩
    order := by
      intro l c r e
      cases l with
      | nil =>
        simp at e
        rw [← e.1, ← e.2]
        refine ⟨by simp [picks], fun a w hw => ?_⟩
        have := h.picks_ge a w hw
        omega
      | cons x l =>
        simp at e
        rw [← e.1,picks]
        exact h.ord.order l c r e.2
  }


private theorem add_blank (h : Suffix q H p (d+1) t) :
    Suffix q H p d (skip :: t) :=
  add_skip {
    ord := h.ord
    picks_ge := fun a w ha => by have := h.picks_ge a w ha; omega
    copies_ge := fun c hc => by have := h.copies_ge c hc; omega
    allowed := h.allowed
  }

variable (H : Digraph) [DecidableRel H] (p : Option Int) (x : Bits)

instance legalDec (a w : Int) : Decidable (legal H p a w) := by
  cases p <;> unfold legal <;> simp only <;> infer_instance

def records (d : Int) (t : Block) : Nat → Block
  | 0 => t
  | k+1 =>
    (if legal H p k d ∧ x.upper k d then pick k d else skip) :: records d t k

def body (q : Nat) : Nat → Block
  | 0 => []
  | k+1 =>
    let w := (q : Int) - (k+1 : Int)
    records H p x w ((if x.lower w then copy w else skip) :: body q k) q

def block (q : Nat) := body H p x q q

private theorem records_ok (h : Suffix q H p d t)
    (hd : 0 ≤ d) (hd' : d < q) (k : Nat) (hk : k ≤ q) :
    Suffix q H p d (records H p x d t k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [records]
    have := ih (by omega)
    split
    · rename_i h'
      exact add_pick this (by omega) (by omega) hd hd' h'.1
    · exact add_skip this

private theorem body_ok (q k : Nat) (hk : k ≤ q) :
    Suffix q H p ((q:Int)-k) (body H p x q k) := by
  induction k with
  | zero =>
    rw [body]
    exact {
      picks_ge := by simp [picks]
      copies_ge := by simp [copies]
      allowed := by simp [picks]
      ord := {
        bounds := by simp [picks]
        cb := by simp [copies]
        increasing := by simp [copies]
        order := by simp
      }
    }
  | succ k ih =>
    rw [body]
    let w := (q : Int) - (k+1 : Int)
    have h : Suffix q H p (w+1) (body H p x q k) := by
      rw [show w+1 = (q:Int) - k by unfold w; omega]
      exact ih (by omega)
    rw [show (q:Int) - (↑(k+1) : Int) = w by unfold w; omega]
    apply records_ok <;> try unfold w; omega
    split
    · exact add_copy h (by unfold w; omega) (by unfold w; omega)
    · exact add_blank h
    · exact Nat.le_refl _

theorem block_ordered (q : Nat) : Ordered q (block H p x q) :=
  (body_ok H p x q q (Nat.le_refl _)).ord

private theorem records_len (d : Int) (t : Block) (k : Nat) :
    (records H p x d t k).length = k + t.length := by
  induction k with
  | zero => simp [records]
  | succ k ih => simp [records,ih]; omega

private theorem body_len (q k : Nat) :
    (body H p x q k).length = k*(q+1) := by
  induction k with
  | zero => simp [body]
  | succ k ih => simp [body,records_len,ih,Nat.succ_mul]; omega


/-- Compile arbitrary bit choices, one pair of functions per block. -/
def layout (q : Nat) : Option Int → List Bits → List Block
  | _, [] => []
  | prev, b :: bs => block H prev b q :: layout q (some 0) bs

variable (q : Nat)

theorem layout_ordered (xs : List Bits) :
    ∀ t ∈ layout H q p xs, Ordered q t := by
  induction xs generalizing p with
  | nil => simp [layout]
  | cons b bs ih =>
    intro t ht
    rw [layout,List.mem_cons] at ht
    rcases ht with rfl|ht
    · exact block_ordered H p b q
    · exact ih _ t ht

theorem layout_allowed (xs : List Bits) : Allowed H p (layout H q p xs) := by
  induction xs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    rw [layout, Allowed]
    exact ⟨(body_ok H p b q q (Nat.le_refl _)).allowed, ih _⟩

theorem layout_length (xs : List Bits) :
    (layout H q p xs).length = xs.length := by
  induction xs generalizing p with
  | nil => rfl
  | cons b bs ih => simp [layout,ih]

theorem layout_total (xs : List Bits) :
    total size (layout H q p xs) = (xs.length : Int) * (q*(q+1) : Nat) := by
  induction xs generalizing p with
  | nil => simp [total,layout]
  | cons b bs ih =>
    rw [layout,total,ih]
    simp [block,size,body_len,Int.add_mul,Int.add_comm]

/-- Linear in the word length for fixed alphabet. -/
def count (q n : Nat) : Int := 2 * (n * ((q : Int)*(q+1) + 1) + 1)

theorem positions_eq (xs : List Bits) :
    positions (layout H q p xs) = count q xs.length := by
  unfold positions count
  rw [layout_length,layout_total]
  simp
  grind only

def labels (xs : List Bits) :=
  flat (xs.length + (1:Int)) (6*q*(count q xs.length+1)) ((layout H q none xs).map pad)

theorem labels_length (xs : List Bits) :
    (labels H q xs).length = count q xs.length := by
  unfold labels
  rw [flat_length,positions_eq]

theorem correctness (xs : List Bits) (hq : 0 < q) :
    success (labels H q xs) ↔
      Cross q H ((layout H q none xs).map picks) ((layout H q none xs).map copies) := by
  have h := cross_iff_padded q H (layout H q none xs) (by omega)
    (layout_ordered H none q xs) (layout_allowed H none q xs)
  rw [layout_length,positions_eq] at h
  exact h.symm


/-! ## Label bounds -/

def Within (k z : Int) := -k ≤ z ∧ z ≤ k

def Small (k : Int) (z : Label) :=
  Within k z.l ∧ Within k z.r ∧ Within k z.f

def radius (q N M : Int) := 3*q + 1 + N*(M + 3*q)

private theorem product_bound (N i k z : Int)
    (hi : 0 ≤ i) (hi' : i ≤ N) (hk : 0 ≤ k) (hz : Within k z) :
    Within (N*k) (i*z) := by
  have := Int.mul_le_mul_of_nonneg_right hi' hk
  have := Int.mul_le_mul_of_nonneg_left hz.2 hi
  have hl := Int.mul_le_mul_of_nonneg_left hz.1 hi
  rw [Int.mul_neg] at hl
  unfold Within
  omega

private theorem bound_label (N M i j μ f : Int) (hq : 0 < q)
    (hi : 0 ≤ i) (hi' : i ≤ N) (hm : 0 ≤ M)
    (hj : Within (M + 3*q) j) (hu : Within (3*(q:Int)+1) μ)
    (hf : Within (N*(M + 3*q)) f) :
    Small (radius q N M) (label N i j μ f) := by
  have := product_bound N i _ _ hi hi' (by omega) hj
  have := product_bound N (N-i) _ _ (by omega) (by omega) (by omega) hj
  simp only [Small,label,left,right,radius,Within] at *
  omega

private theorem bound_entry (N M i : Int) (hq : 0 < q)
    (hi : 0 ≤ i) (hi' : i ≤ N) (hm : 0 ≤ M) (t : Block) (h : Ordered q t)
    (x : Test) (hx : x ∈ t) :
    Small (radius q N M) (entry N M i x) := by
  have aux (z : Int) (hz : Within (M+3*q) z) :
      Within (N*(M+3*q)) (N*z) :=
    product_bound N N _ _ (by omega) (by omega) (by omega) hz
  cases x with
  | pick a w =>
    have hmem : (a,w) ∈ picks t := by
      clear h
      induction t with
      | nil => simp at hx
      | cons x t ih =>
        cases x <;> simp [picks] at * <;> grind
    have := h.bounds a w hmem
    apply bound_label q N M i _ _ _ hq hi hi' hm
    · simp [Within,jump]; omega
    · simp [Within,average]; omega
    · rw [threshold,show 3*N*a - N*M = N*(3*a-M) by grind only]
      apply aux; unfold Within; omega
  | copy d =>
    have hmem : d ∈ copies t := by
      clear h
      induction t with
      | nil => simp at hx
      | cons x t ih =>
        cases x <;> simp [copies] at * <;> grind
    have := h.cb d hmem
    apply bound_label q N M i _ _ _ hq hi hi' hm
    · simp [Within,jump]; omega
    · simp [Within,average]; omega
    · rw [threshold,show 3*N*d = N*(3*d) by grind only]
      apply aux; unfold Within; omega
  | skip =>
    apply bound_label q N M i _ _ _ hq hi hi' hm
    · simp [Within,jump]; omega
    · simp [Within,average]; omega
    · rw [threshold,← Int.mul_neg]
      apply aux; unfold Within; omega

private theorem bound_flat (N M : Int) (hq : 0 < q) (hm : 0 ≤ M)
    (ts : List Block) (hl : (ts.length : Int)+1 ≤ N) (ht : ∀ t ∈ ts, Ordered q t) :
    ∀ z ∈ flat N M ts, Small (radius q N M) z := by
  induction ts with
  | nil =>
    have hp := Int.mul_nonneg (show 0 ≤ N by simp at hl; omega) hm
    have := Int.mul_le_mul_of_nonneg_left
      (show M ≤ M + 3*q by omega) (show 0 ≤ N by simp at hl; omega)
    simp [flat, Small, Within, radius]
    omega
  | cons t ts ih =>
    intro z hz
    simp only [flat,List.mem_cons,List.mem_append,List.mem_map] at hz
    have hi : 0 ≤ N - (ts.length+1:Int) := by simp at hl; omega
    rcases hz with rfl | ⟨x,hx,rfl⟩ | hz
    · apply bound_label q N M _ _ _ _ hq hi (by omega) hm
      · unfold Within; omega
      · unfold Within; omega
      · have := Int.mul_nonneg (show 0 ≤ N by omega) (show 0 ≤ M+3*q by omega)
        unfold Within; omega
    · exact bound_entry q N M _ hq hi (by omega) hm t (ht t (by simp)) x hx
    · exact ih (by omega) (fun u hu => ht u (List.mem_cons_of_mem _ hu)) z hz

/-- An explicit quadratic bound on all three label magnitudes. -/
theorem labels_small (xs : List Bits) (hq : 0 < q) :
    ∀ z ∈ labels H q xs,
      Small (radius q (xs.length+1 : Int) (6*q*(count q xs.length+1))) z := by
  have hm := (position_bounds (layout H q none xs)).1
  rw [positions_eq] at hm
  apply bound_flat q _ _ hq (Int.mul_nonneg (by omega) (by omega))
  · simp [layout_length]
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact pad_ordered (layout_ordered H none q xs u hu)

end Mobile.Layout
