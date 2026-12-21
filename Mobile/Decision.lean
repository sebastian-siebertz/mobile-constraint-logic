module
public import Mobile.Space

/-! # Evaluating the bounded searches

Enumerate assignments by branching on one bit at a time. In particular,
no list of all independent sets or all orientations is needed.
-/
@[expose] public section
namespace Mobile.Space

variable {X Y : Type}

/-- Streaming existential quantifier. -/
structure Scan (Y : Type) where
  any : (Y → Bool) → Bool
  spec : ∀ p, any p = true ↔ ∃ y, p y = true

def vectors [DecidableEq X] (p : (X → Bool) → Bool) : List X → (X → Bool) → Bool
  | [], v => p v
  | x :: xs, v =>
    vectors p xs (fun i => if i = x then false else v i) ||
    vectors p xs (fun i => if i = x then true else v i)

theorem vectors_iff [DecidableEq X] (p : (X → Bool) → Bool) (xs : List X) (v : X → Bool) :
    vectors p xs v = true ↔ ∃ w, p w = true ∧ ∀ i, i ∉ xs → w i = v i := by
  induction xs generalizing v with
  | nil =>
    simp only [vectors,List.not_mem_nil,not_false_eq_true,true_implies]
    exact ⟨fun h => ⟨v,h,by simp⟩,fun ⟨w,h,k⟩ => funext k ▸ h⟩
  | cons x xs ih =>
    rw [vectors,Bool.or_eq_true,ih,ih]
    constructor
    · rintro (⟨w,h,k⟩|⟨w,h,k⟩) <;> refine ⟨w,h,fun i a => ?_⟩ <;>
        simp only [List.mem_cons,not_or] at a <;> simp [k i a.2,a.1]
    · rintro ⟨w,h,k⟩
      have work (i : X) (hi : i ∉ xs) : w i = if i = x then w x else v i := by
        split
        · congr
        · exact k i (by simp_all)
      cases eq : w x
      · exact .inl ⟨w,h,by simpa only [eq] using work⟩
      · exact .inr ⟨w,h,by simpa only [eq] using work⟩

structure Roster (X : Type) where
  items : List X
  mem : ∀ i, i ∈ items
  nodup : items.Nodup

def vectorScan [DecidableEq X] (xs : Roster X) : Scan (X → Bool) where
  any p := vectors p xs.items (fun _ => false)
  spec p := by simp [vectors_iff,xs.mem]

def countUp (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n+1 => p n || countUp p n

theorem countUp_iff (p : ℕ → Bool) (n : ℕ) :
    countUp p n = true ↔ ∃ i < n, p i = true := by
  induction n with
  | zero => simp [countUp]
  | succ n ih =>
    rw [countUp,Bool.or_eq_true,ih]
    constructor
    · rintro (h|⟨i,a,b⟩)
      · exact ⟨n,by omega,h⟩
      · exact ⟨i,by omega,b⟩
    · rintro ⟨i,a,b⟩
      by_cases h : i = n
      · exact .inl (h ▸ b)
      · exact .inr ⟨i,by omega,b⟩

def numbers (n : ℕ) : Scan (Fin n) where
  any p := countUp (fun i => if h : i < n then p ⟨i,h⟩ else false) n
  spec p := by
    rw [countUp_iff]
    exact ⟨fun ⟨i,h,a⟩ => ⟨⟨i,h⟩,by simpa [h] using a⟩,
      fun ⟨⟨i,h⟩,a⟩ => ⟨i,h,by simp [h,a]⟩⟩

def Scan.prod (a : Scan X) (b : Scan Y) : Scan (X × Y) where
  any p := a.any fun x => b.any fun y => p (x,y)
  spec p := by simp [a.spec,b.spec]

def allIndices (xs : Roster X) : Scan X where
  any p := xs.items.any p
  spec p := by simp [xs.mem]

def evaluate (scan : Scan Y) (read : Y → X) (check : X → X → Bool) : ℕ → X → X → Bool
  | 0, s, t => check s t
  | d+1, s, t => scan.any fun k =>
    evaluate scan read check d s (read k) && evaluate scan read check d (read k) t

theorem evaluate_iff (scan : Scan Y) (read : Y → X) (check : X → X → Bool)
    {r : X → X → Prop} (spec : ∀ s t, check s t = true ↔ localTest r s t)
    (d : ℕ) (s t : X) :
    evaluate scan read check d s t = true ↔ (search read d s t).holds (localTest r) := by
  induction d generalizing s t with
  | zero => exact spec s t
  | succ d ih =>
    simp only [evaluate,scan.spec,Bool.and_eq_true,ih,search,Query.holds]

namespace Token
variable {U : Type} [Fintype U] [DecidableEq U] (H : Graph U) [DecidableRel H.edge]

def check (p q : H.Placement) : Bool :=
  decide ((∀ i, p.occ i = q.occ i) ∨ ∃ i j, H.edge i j ∧
    ∀ k, p.occ k + (if k = j then 1 else 0) = q.occ k + (if k = i then 1 else 0))

theorem check_iff (p q : H.Placement) : check H p q = true ↔ localTest H.Move p q := by
  rw [check,decide_eq_true_iff,test H]
  congr!

def decideReach (xs : Roster U) (s t : H.Placement) :=
  evaluate (vectorScan xs) (decode H) (check H) (Fintype.card U) s t

theorem correct (xs : Roster U) (s t : H.Placement) :
    decideReach H xs s t = true ↔ H.Reach s t :=
  (evaluate_iff _ _ _ (check_iff H) _ _ _).trans (decide_slides H s t 0).1

end Token

namespace Logic
variable {W E : Type} [Fintype W] [Fintype E] [DecidableEq W] [DecidableEq E]
    (G : Board W E) [DecidableRel G.adj]

local instance decTest (s t : State W E) : Decidable (test G s t) := by
  unfold test Board.Ordinary Board.Available Board.AgreesOff
  infer_instance

def check (s t : State W E) := decide (test G s t)

omit [Fintype W] in
theorem check_iff (s t : State W E) : check G s t = true ↔ localTest G.Step s t := by
  rw [check,decide_eq_true_iff,local_iff]

def decideReach (vs : Roster W) (es : Roster E) (b : ℕ) (s t : State W E) :=
  let bits := b+Fintype.card E
  let scan := (allIndices vs).prod ((vectorScan es).prod (numbers (2^bits)))
  evaluate scan (readState bits) (check G) (Fintype.card W+Fintype.card E) s t

theorem correct (vs : Roster W) (es : Roster E)
    {b : ℕ} (s t : State W E) (source : s.q < 2^b)
    (prices : ∀ e i, G.cost e i < 2^b) :
    decideReach G vs es b s t = true ↔ G.Walk s t :=
  (evaluate_iff _ _ _ (check_iff G) _ _ _).trans (decide_board G s t source prices 0).1

end Logic
end Mobile.Space
