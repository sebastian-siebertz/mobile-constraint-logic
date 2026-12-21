module
public import Std

@[expose] public section
/-!
# Cost reduction on weighted paths (§3.6)

Local semantics on vertices 0 through n, including an explicit arrow for
each edge. The first d edges have endpoint costs (2,1) and the remaining
edges (1,2). All walks, including partial backtracks, are allowed.
The external availability check at a junction is separate from this path.
-/

namespace Mobile.Subdivision

/-- At edge k, true designates the endpoint k + 1. Values outside
the edge interval are inert. -/
structure Point where
  pos : Int
  cash : Int
  heads : Int → Bool

def directed (i q : Int) : Point := ⟨i,q, fun k => decide (k < i)⟩

def leftCost (d k : Int) : Int := if k < d then 2 else 1
def rightCost (d k : Int) : Int := if k < d then 1 else 2

theorem unary (d k : Int) :
    (leftCost d k, rightCost d k) = (2,1) ∨ (leftCost d k, rightCost d k) = (1,2) := by
  unfold leftCost rightCost; split <;> simp

def available (n : Int) (s : Point) :=
  (0 < s.pos → s.heads (s.pos-1) = true) ∧ (s.pos < n → s.heads s.pos = false)

theorem available_directed (n i q : Int) : available n (directed i q) := by
  simp [available, directed]
  omega

/-- One step from k to k+1 at the true endpoint costs. Backwards
traversals use this relation in the opposite direction. -/
structure Forward (n d : Int) (s t : Point) : Prop where
  nonneg : 0 ≤ s.pos
  bound : s.pos < n
  next : t.pos = s.pos + 1
  before : available n s
  after : available n t
  unchanged : ∀ k, k ≠ s.pos → s.heads k = t.heads k
  paid : leftCost d s.pos ≤ s.cash
  budget : t.cash + leftCost d s.pos = s.cash + rightCost d s.pos

variable {n d : Int} {s t u : Point}

theorem Forward.arrow (p : Forward n d s t) :
    s.heads s.pos = false ∧ t.heads s.pos = true := by
  refine ⟨p.before.2 p.bound, ?_⟩
  have h := p.after.1 (by have := p.nonneg; have := p.next; omega)
  simpa [p.next] using h

theorem Forward.backwards_paid (p : Forward n d s t) : rightCost d s.pos ≤ t.cash := by
  have := p.paid
  have := p.budget
  omega

inductive Travel (n d : Int) (s : Point) : Point → Prop where
  | refl : Travel n d s s
  | append {t u : Point} : Travel n d s t → (Forward n d t u ∨ Forward n d u t) → Travel n d s u

theorem Travel.trans (p : Travel n d s t) (q : Travel n d t u) : Travel n d s u := by
  induction q with
  | refl => exact p
  | append _ step ih => exact .append ih step

theorem Travel.rev (p : Travel n d s t) : Travel n d t s := by
  induction p with
  | refl => exact .refl
  | append _ step ih => exact Travel.trans (.append .refl step.symm) ih

/-- The budget differs from this V-shaped function by a constant. -/
def height (d i : Int) := if i < d then d-i else i-d

theorem height_step (d i : Int) :
    height d (i+1) + leftCost d i = height d i + rightCost d i := by
  unfold height leftCost rightCost
  split <;> split <;> omega

theorem Forward.balance (f : Forward n d s t) :
    s.cash - height d s.pos = t.cash - height d t.pos := by
  have := f.budget
  have := height_step d s.pos
  rw [f.next]
  omega

theorem Travel.balance (p : Travel n d s t) :
    s.cash - height d s.pos = t.cash - height d t.pos := by
  induction p with
  | refl => rfl
  | append _ step ih =>
    rcases step with f | f
    · exact ih.trans f.balance
    · exact ih.trans f.balance.symm

/-- For each edge, the exclusive-or of the arrow and the predicate
"the agent lies to its right" is invariant. -/
def signature (s : Point) (k : Int) : Bool := s.heads k ^^ decide (k < s.pos)

theorem Forward.signature (f : Forward n d s t) (k : Int) :
    Subdivision.signature s k = Subdivision.signature t k := by
  unfold Subdivision.signature
  rw [f.next]
  by_cases eq : k = s.pos
  · subst k
    simp [f.arrow.1, f.arrow.2, show s.pos < s.pos+1 by omega]
  · have eq' : (k < s.pos+1) ↔ k < s.pos := by omega
    simp [eq', f.unchanged k eq]

theorem Travel.signature (p : Travel n d s t) (k : Int) :
    Subdivision.signature s k = Subdivision.signature t k := by
  induction p with
  | refl => rfl
  | append _ step ih =>
    rcases step with f | f
    · exact ih.trans (f.signature k)
    · exact ih.trans (f.signature k).symm

/-- In particular, even an arbitrarily long excursion restores *all*
arrows and the budget on returning to the same vertex. -/
theorem excursion (p : Travel n d s t) (same : s.pos = t.pos) : s = t := by
  have bal := p.balance
  have sig := p.signature
  have cash : s.cash = t.cash := by rw [same] at bal; omega
  have heads : s.heads = t.heads := by
    funext k
    specialize sig k
    unfold signature at sig
    rw [same] at sig
    cases e : decide (k < t.pos) <;> simpa [e] using sig
  cases s; cases t
  simp_all

theorem follows {i q} (p : Travel n d (directed i q) t) :
    t = directed t.pos t.cash := by
  have heads : t.heads = fun k => decide (k < t.pos) := by
    funext k
    have sig := p.signature k
    simp only [signature, directed] at sig
    have e : (decide (k < i) ^^ decide (k < i)) = false := by cases decide (k < i) <;> rfl
    have e2 : false = (t.heads k ^^ decide (k < t.pos)) := e.symm.trans sig
    cases v : t.heads k <;> cases w : decide (k < t.pos) <;> simp only [v,w] at e2 <;> first | rfl | contradiction
  cases t
  simp_all [directed]

theorem canonical_step {i q r : Int} (lo : 0 ≤ i) (hi : i < n)
    (pay : leftCost d i ≤ q) (balance : r + leftCost d i = q + rightCost d i) :
    Forward n d (directed i q) (directed (i+1) r) := by
  refine ⟨lo,hi,rfl,available_directed ..,available_directed ..,?_,pay,balance⟩
  intro k ne
  simp [directed] at *
  omega

theorem height_zero (hd : 0 ≤ d) : height d 0 = d := by
  unfold height; split <;> omega

theorem height_last (hd : d ≤ n) : height d n = n-d := by
  unfold height; split <;> omega

/-- At every step, a walk which has reached the bottom of the V must
have started with enough money to pay for all the downhill edges. -/
theorem crossing_threshold {q : Int} (p : Travel n d (directed 0 q) t)
    (hd : 0 < d) : t.pos < d ∨ d+1 ≤ q := by
  induction p with
  | refl => exact .inl hd
  | @append a b prev step ih =>
    have bal : q - height d 0 = a.cash - height d a.pos := prev.balance
    rw [height_zero (by omega)] at bal
    rcases ih with below | paid
    · rcases step with f | f
      · have := f.next
        have pay := f.paid
        rw [leftCost,ite_eq_left below] at pay
        rw [height,ite_eq_left below] at bal
        omega
      · have := f.next; omega
    · exact .inr paid

theorem nonzero_or_stationary (p : Travel n d s t) : 1 ≤ s.cash ∨ t = s := by
  induction p with
  | refl => exact .inr rfl
  | append _ step ih =>
    rcases ih with pos | rfl
    · exact .inl pos
    · left
      rcases step with f | f
      · have pay := f.paid; unfold leftCost at pay; split at pay <;> omega
      · have pay := f.backwards_paid; unfold rightCost at pay; split at pay <;> omega

/-- Construct the entire monotone walk, including every intermediate
arrow and budget. -/
theorem ascend {q : Int} (hd : 0 ≤ d) (pay : d+1 ≤ q) (i : Nat) (hi : (i:Int) ≤ n) :
    Travel n d (directed 0 q) (directed i (q-d+height d i)) := by
  induction i with
  | zero =>
    rw [Int.natCast_zero,height_zero hd,show q-d+d = q by omega]
    exact .refl
  | succ i ih =>
    have previous := ih (by omega)
    rw [Int.natCast_succ]
    refine .append previous (.inl (canonical_step (by omega) (by omega) ?_ ?_))
    · unfold leftCost height
      split <;> omega
    · have := height_step d i
      omega

/-- Reachability between the prescribed endpoints of a nonempty
replacement path, with no restriction on the shape of the walk. -/
theorem endpoints {q r : Int} (positive : 0 < n) (hd : 0 ≤ d) (hn : d ≤ n) :
    Travel n d (directed 0 q) (directed n r) ↔ d+1 ≤ q ∧ r = q-d+(n-d) := by
  constructor
  · intro p
    have cash : q - height d 0 = r - height d n := p.balance
    rw [height_zero hd,height_last hn] at cash
    refine ⟨?_, by omega⟩
    by_cases zero : d = 0
    · rcases nonzero_or_stationary p with pay | eq
      · change 1 ≤ q at pay
        omega
      · have : n = 0 := congrArg Point.pos eq
        omega
    · rcases crossing_threshold p (by omega) with low | pay
      · change n < d at low
        omega
      · exact pay
  · rintro ⟨pay, rfl⟩
    have eq : (n.toNat : Int) = n := by omega
    have p := ascend (n := n) hd pay n.toNat (by omega)
    rwa [eq,height_last hn] at p

/-- In the notation of the manuscript the length is a+b-2 and the
first a-1 edges decrease the budget. -/
theorem subdivision {a b q r : Int} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Travel (a+b-2) (a-1) (directed 0 q) (directed (a+b-2) r) ↔
      a ≤ q ∧ r = q-a+b := by
  rw [endpoints (by omega) (by omega) (by omega)]
  omega

theorem subdivision_reverse {a b q r : Int} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Travel (a+b-2) (a-1) (directed (a+b-2) q) (directed 0 r) ↔
      b ≤ q ∧ r = q-b+a := by
  constructor
  · intro p
    have := (subdivision ha hb).mp p.rev
    omega
  · intro h
    exact ((subdivision ha hb).mpr (by omega)).rev

/-- A pendant starts at its leaf, has only (1,2) edges and finishes
at the root. The iff includes zero-length pendants. -/
theorem pendant {Q r : Int} (h : 1 ≤ Q) :
    Travel (Q-1) 0 (directed 0 1) (directed (Q-1) r) ↔ r = Q := by
  by_cases e : Q = 1
  · subst Q
    constructor
    · intro p
      have same := excursion p rfl
      exact (congrArg Point.cash same).symm
    · rintro rfl; exact .refl
  · rw [endpoints (by omega) (by omega) (by omega)]
    omega

theorem pendant_reverse {Q r : Int} (h : 1 ≤ Q) :
    Travel (Q-1) 0 (directed (Q-1) r) (directed 0 1) ↔ r = Q :=
  ⟨fun p => (pendant h).mp p.rev, fun eq => ((pendant h).mpr eq).rev⟩

end Mobile.Subdivision
