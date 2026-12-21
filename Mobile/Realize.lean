module
public import Mobile.Layout

@[expose] public section

/-!
# Realizing words and copies by independent bit choices

The two rows may be rewritten arbitrarily, subject only to preserving
the entire opposite row of raw bits. Crossings are guarded by 'success'
on the list of actual labels. We prove that reachability between the
canonical endpoints is exactly valid single-letter reconfiguration.
-/

namespace Mobile.Realize

open Mobile.Scan Mobile.Scan.Test Mobile.Words Mobile.Layout Relation

abbrev Top := List (Int → Int → Bool)
abbrev Bottom := List (Int → Bool)

def chosen (p a b d : Int) := decide (b = p ∧ d = a)

def code : Int → Word → Top
  | _, [] => []
  | p, a :: w => chosen p a :: code a w

def mask (y : Lower) : Bottom := y.map (fun xs d => decide (d ∈ xs))

/-- The two arguments give the upper and lower bits independently.
They have the same number of blocks at every use in the simulation. -/
def combine (u : Top) (v : Bottom) : List Bits := List.zipWith Bits.mk u v

@[simp] theorem combine_upper (u : Top) (v : Bottom) (h : u.length = v.length) :
    (combine u v).map Bits.upper = u := by
  induction u generalizing v with
  | nil => simp [combine]
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      change a :: (combine u v).map Bits.upper = _
      rw [ih _ (by simpa using h)]

@[simp] theorem combine_lower (u : Top) (v : Bottom) (h : u.length = v.length) :
    (combine u v).map Bits.lower = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [combine]
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      change b :: (combine u v).map Bits.lower = _
      rw [ih _ (by simpa using h)]

@[simp] theorem code_length (p : Int) (w : Word) : (code p w).length = w.length := by
  induction w generalizing p <;> simp_all [code]

@[simp] theorem mask_length (y : Lower) : (mask y).length = y.length := by simp [mask]

variable (H : Digraph) [DecidableRel H] (q : Nat)

def top (xs : List Bits) := (layout H q none xs).map picks
def bottom (xs : List Bits) := (layout H q none xs).map copies

private theorem records_copies (p : Option Int) (x : Bits) (d : Int)
    (t : Block) (k : Nat) : copies (records H p x d t k) = copies t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [records]; split <;> exact ih

private theorem records_picks (p : Option Int) (x y : Bits) (d : Int)
    (t u : Block) (k : Nat) (hx : x.upper = y.upper) (ht : picks t = picks u) :
    picks (records H p x d t k) = picks (records H p y d u k) := by
  induction k with
  | zero => exact ht
  | succ k ih =>
    rw [records,records,hx]
    split <;> simp [picks,ih]

private theorem body_picks (p : Option Int) (x y : Bits)
    (hx : x.upper = y.upper) (k : Nat) :
    picks (body H p x q k) = picks (body H p y q k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [body,body]
    apply records_picks _ _ _ _ _ _ _ _ hx
    split <;> split <;> exact ih

private theorem body_copies (p : Option Int) (x y : Bits)
    (hx : x.lower = y.lower) (k : Nat) :
    copies (body H p x q k) = copies (body H p y q k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [body,records_copies,hx]
    split <;> simp [copies,ih]

/-- Every setting of the other bits gives the same selected records. -/
theorem top_independent {xs ys : List Bits} (h : xs.map Bits.upper = ys.map Bits.upper) :
    top H q xs = top H q ys := by
  suffices ∀ p, (layout H q p xs).map picks = (layout H q p ys).map picks from this none
  intro p
  induction xs generalizing p ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp at h
      simp only [layout,List.map_cons,block,body_picks H q p x y h.1, ih h.2]

theorem bottom_independent {xs ys : List Bits} (h : xs.map Bits.lower = ys.map Bits.lower) :
    bottom H q xs = bottom H q ys := by
  suffices ∀ p, (layout H q p xs).map copies = (layout H q p ys).map copies from this none
  intro p
  induction xs generalizing p ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp at h
      simp only [layout,List.map_cons,block,body_copies H q p x y h.1, ih h.2]


private theorem record_slot (p : Option Int) (x : Bits) (a b d : Int) (t : Block) (k : Nat)
    (hx : x.upper = chosen a b) (ha : 0 ≤ a) (hl : legal H p a b) :
    picks (records H p x d t k) =
      if a < (k : Int) ∧ d = b then (a,b) :: picks t else picks t := by
  induction k with
  | zero => simp [records, show ¬a < (0:Int) by omega]
  | succ k ih =>
    rw [records,hx]
    simp only [chosen, decide_eq_true_eq]
    split
    · rename_i h
      rw [picks,ih]
      rw [ite_eq_right (by omega),ite_eq_left (by omega), h.2.1,h.2.2]
    · rename_i h
      rw [picks,ih]
      split
      · rw [ite_eq_left (by omega)]
      · rw [ite_eq_right (by
          rintro ⟨hk,rfl⟩
          have he : a = (k:Int) := by omega
          exact h (by rw [← he]; exact ⟨hl, rfl,rfl⟩))]

private theorem record_body (p : Option Int) (x : Bits) (a b : Int) (k : Nat)
    (hx : x.upper = chosen a b) (ha : 0 ≤ a) (ha' : a < q) (hb : b < q)
    (hl : legal H p a b) :
    picks (body H p x q k) = if (q:Int) - k ≤ b then [(a,b)] else [] := by
  induction k with
  | zero => rw [body,picks,ite_eq_right (by omega)]
  | succ k ih =>
    simp only [body,record_slot H p x a b _ _ _ hx ha hl,ha',true_and]
    have aux (w : Int) :
        picks ((if x.lower w then copy w else skip) :: body H p x q k) =
        picks (body H p x q k) := by split <;> rfl
    rw [aux,ih]
    split
    · rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    · split
      · rw [ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega)]

private theorem copy_body (p : Option Int) (x : Bits) (b : Int) (k : Nat)
    (hx : x.lower = fun d => decide (d ∈ [b])) (hb : b < q) :
    copies (body H p x q k) = if (q:Int) - k ≤ b then [b] else [] := by
  induction k with
  | zero => rw [body,copies,ite_eq_right (by omega)]
  | succ k ih =>
    simp only [body, records_copies,hx,decide_eq_true_eq,List.mem_singleton]
    split
    · rename_i h
      rw [copies,ih,ite_eq_right (by omega),ite_eq_left (by omega),h]
    · simp only [copies,ih]
      split
      · rw [ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega)]

private theorem blank_body (p : Option Int) (x : Bits) (k : Nat)
    (hx : x.lower = fun d => decide (d ∈ ([] : List Int))) :
    copies (body H p x q k) = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [body,records_copies,hx,copies,ih]

/-- Every block contains a single in-range letter or is blank.
This also covers the all-zero row used at endpoints. -/
def InRange (q : Nat) (y : Lower) :=
  ∀ v ∈ y, v = [] ∨ ∃ b : Int, 0 ≤ b ∧ b < q ∧ v = [b]

private theorem legal_upper (p : Option Int) (a : Int) (u : Word) (xs : List Bits)
    (hx : xs.map Bits.upper = code a u) (ha : 0 ≤ a) (ha' : a < q)
    (hw : Valid q H p u) (hal : a = p.getD 0) :
    (layout H q (p.map (fun _ => 0)) xs).map picks = encode a u := by
  induction u generalizing p a xs with
  | nil => cases xs <;> simp_all [code,layout,encode]
  | cons b u ih =>
    cases xs with
    | nil => simp [code] at hx
    | cons x xs =>
      simp [code] at hx
      rw [Valid] at hw
      have hl : legal H (p.map (fun _ => 0)) a b := by
        cases p with
        | none => exact hal
        | some z =>
          change a = z at hal
          subst a
          exact hw.2.2.1 z rfl
      have hu := record_body H q _ x a b q hx.1 ha ha' hw.2.1 hl
      rw [ite_eq_left (by have := hw.1; omega)] at hu
      rw [layout,List.map_cons,encode,block,hu]
      exact congrArg ([(a,b)] :: ·) (ih (some b) b xs hx.2 hw.1 hw.2.1 hw.2.2.2 rfl)

theorem realize_upper (hq : 0 < q) (w : Word) (hw : Valid q H none w)
    (xs : List Bits) (hx : xs.map Bits.upper = code 0 w) :
    top H q xs = encode 0 w :=
  legal_upper H q none 0 w xs hx (by omega) (by omega) hw rfl

theorem realize_lower (y : Lower) (hy : InRange q y) (xs : List Bits)
    (hx : xs.map Bits.lower = mask y) : bottom H q xs = y := by
  suffices ∀ p, (layout H q p xs).map copies = y from this none
  intro p
  induction y generalizing p xs with
  | nil => cases xs <;> simp_all [layout,mask]
  | cons v y ih =>
    cases xs with
    | nil => simp [mask] at hx
    | cons x xs =>
      rw [List.map_cons,mask,List.map_cons,List.cons.injEq] at hx
      have hh := ih (fun u hu => hy u (List.mem_cons_of_mem _ hu)) xs hx.2 (some 0)
      rw [layout,List.map_cons,hh,block]
      rcases hy v (by simp) with rfl|⟨b,hb,hb',rfl⟩
      · rw [blank_body H q p x q hx.1]
      · rw [copy_body H q p x b q hx.1 hb',ite_eq_left (by omega)]


omit [DecidableRel H] in
theorem full_range (w : Word) (p : Option Int) (hv : Valid q H p w) :
    InRange q (full w) := by
  induction w generalizing p with
  | nil => simp [full,InRange]
  | cons a w ih =>
    rw [Valid] at hv
    intro v h
    change v ∈ [a] :: full w at h
    rcases List.mem_cons.mp h with rfl|h
    · exact .inr ⟨a,hv.1,hv.2.1,rfl⟩
    · exact ih _ hv.2.2.2 v h

omit [DecidableRel H] in
theorem partial_range (w : Word) (p : Option Int) (hv : Valid q H p w)
    (y : Lower) (hc : PartialCopy w y) : InRange q y ∧ w.length = y.length := by
  induction w generalizing p y with
  | nil => cases y <;> simp_all [PartialCopy,InRange]
  | cons a w ih =>
    rw [Valid] at hv
    cases y with
    | nil => cases hc
    | cons b y =>
      rw [PartialCopy] at hc
      have hy : InRange q y ∧ w.length = y.length := by
        rcases hc with ⟨_,h⟩|⟨_,rfl⟩
        · exact ih _ hv.2.2.2 y h
        · exact ⟨full_range H q w _ hv.2.2.2, by simp [full]⟩
      refine ⟨?_,by simp [hy.2]⟩
      intro v h
      rcases List.mem_cons.mp h with rfl|h
      · rcases hc with ⟨rfl,_⟩|⟨rfl,_⟩
        · exact .inr ⟨a,hv.1,hv.2.1,rfl⟩
        · exact .inl rfl
      · exact hy.1 v h

def write (w : Word) (y : Lower) : List Bits := combine (code 0 w) (mask y)
def blank (w : Word) : Lower := List.replicate w.length []

theorem write_upper {w : Word} {y : Lower} (h : w.length = y.length) :
    (write w y).map Bits.upper = code 0 w := combine_upper _ _ (by simp [h])

theorem write_lower {w : Word} {y : Lower} (h : w.length = y.length) :
    (write w y).map Bits.lower = mask y := combine_lower _ _ (by simp [h])

theorem realize (hq : 0 < q) (w : Word) (hw : Valid q H none w)
    (y : Lower) (hy : InRange q y) (h : w.length = y.length) :
    top H q (write w y) = encode 0 w ∧ bottom H q (write w y) = y :=
  ⟨realize_upper H q hq w hw _ (write_upper h),realize_lower H q y hy _ (write_lower h)⟩

theorem crossing (hq : 0 < q) (w : Word) (hw : Valid q H none w)
    (y : Lower) (hc : PartialCopy w y) : success (labels H q (write w y)) := by
  have hy := partial_range H q w none hw y hc
  have hr := realize H q hq w hw y hy.1 hy.2
  exact (correctness H q _ hq).mpr ⟨w,hw,hr.1,(congrArg (PartialCopy w) hr.2).mpr hc⟩

inductive State where
  | left (xs : List Bits)
  | right (xs : List Bits)

open State

/-- Neither validity nor any semantic condition restricts edits.
Only the list of bits on the opposite row must be preserved. -/
inductive Move : State → State → Prop where
  | lower {xs ys} : xs.map Bits.upper = ys.map Bits.upper → Move (left xs) (left ys)
  | upper {xs ys} : xs.map Bits.lower = ys.map Bits.lower → Move (right xs) (right ys)
  | across {xs} : success (labels H q xs) → Move (left xs) (right xs)
  | back {xs} : success (labels H q xs) → Move (right xs) (left xs)

def initialState (w : Word) := left (write w (blank w))

theorem simulate_change (hq : 0 < q) {u v : Word} (h : Change q H u v) :
    ReflTransGen (Move H q) (initialState u) (initialState v) := by
  obtain ⟨hu,hv,hd⟩ := h
  obtain ⟨y,h₁,h₂⟩ := (common_copy u v).mp hd
  have l₁ := (partial_range H q u none hu y h₁).2
  have l₂ := (partial_range H q v none hv y h₂).2
  have h₃ : Move H q (initialState u) (left (write u y)) :=
    .lower ((write_upper (w := u) (y := blank u) (by simp [blank])).trans (write_upper l₁).symm)
  have h₄ : Move H q (right (write u y)) (right (write v y)) :=
    .upper ((write_lower l₁).trans (write_lower l₂).symm)
  have h₅ : Move H q (left (write v y)) (initialState v) :=
    .lower ((write_upper l₂).trans (write_upper (w := v) (y := blank v) (by simp [blank])).symm)
  have a := crossing H q hq u hu y h₁
  have b := crossing H q hq v hv y h₂
  exact .tail (.tail (.tail (.tail (.single h₃) (.across a)) h₄) (.back b)) h₅

def project : State → Page
  | State.left xs => .left (top H q xs) (bottom H q xs)
  | State.right xs => .right (top H q xs) (bottom H q xs)

theorem project_move (hq : 0 < q) {s t : State} (h : Move H q s t) :
    RowMove q H (project H q s) (project H q t) := by
  cases h with
  | lower e =>
    rw [project,project,top_independent H q e]
    exact .lower
  | upper e =>
    rw [project,project,bottom_independent H q e]
    exact .upper
  | across e => exact .across ((correctness H q _ hq).mp e)
  | back e => exact .back ((correctness H q _ hq).mp e)

theorem project_initial (hq : 0 < q) (w : Word) (hw : Valid q H none w) :
    project H q (initialState w) = start w := by
  have hy : InRange q (blank w) := by
    intro v h
    exact .inl (List.eq_of_mem_replicate h)
  have hr := realize H q hq w hw (blank w) hy (by simp [blank])
  unfold initialState
  rw [project,hr.1,hr.2]
  rfl

/-- Word reachability with actual (flattened, padded, left/right) scan guards. -/
theorem word_iff_scan_moves (hq : 0 < q) (u v : Word)
    (hu : Valid q H none u) (hv : Valid q H none v) :
    ReflTransGen (Change q H) u v ↔
      ReflTransGen (Move H q) (initialState u) (initialState v) := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact (ih e.1).trans (simulate_change H q hq e)
  · intro h
    apply (word_iff_rows q H u v).mpr
    rw [← project_initial H q hq u hu, ← project_initial H q hq v hv]
    exact h.lift (project H q) (fun _ _ => project_move H q hq)

end Mobile.Realize
