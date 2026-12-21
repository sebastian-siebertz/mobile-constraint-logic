module
public import Mobile.Search
public import Mathlib.Data.Nat.Log

/-! # A deterministic depth-first space bound

A branch ranges over one finite register. Its width is the number of bits
needed to index the choices. Subqueries of a conjunction or disjunction
reuse the workspace. A frame keeps the two endpoint registers, a new
midpoint and a return flag. The space of a query is its peak stack usage,
excluding the read-only instance and the fixed program text.
-/
@[expose] public section
namespace Mobile.Space
open Relation
variable {X Y : Type} {r : X → X → Prop} {s x t : X} {m n : ℕ}

theorem split (path : Steps r s n t) (h : m ≤ n) :
    ∃ z, Steps r s m z ∧ Steps r z (n-m) t := by
  induction path with
  | start =>
    obtain rfl : m = 0 := by omega
    exact ⟨_,.start,.start⟩
  | @step n x y path edge ih =>
    by_cases b : m ≤ n
    · obtain ⟨z,l,u⟩ := ih b
      rw [show n+1-m = n-m+1 by omega]
      exact ⟨z,l,u.step edge⟩
    · obtain rfl : m = n+1 := by omega
      rw [Nat.sub_self]
      exact ⟨_,path.step edge,.start⟩

/-- Resource semantics for a finite decision tree. A leaf runs the local
test. A scan enumerates possible contents of a register in order, and
its right subcall runs only after its left subcall has returned. -/
inductive Query (X Y : Type) where
  | test (s t : X)
  | scan (s t : X) (left right : Y → Query X Y)

namespace Query
def holds (localTest : X → X → Prop) : Query X Y → Prop
  | test s t => localTest s t
  | scan _ _ l u => ∃ k, holds localTest (l k) ∧ holds localTest (u k)

/-- All downward calls have a common bound. Each scan keeps its endpoints
and a midpoint until both children have returned. -/
inductive Fits (bits work : ℕ) : Query X Y → ℕ → Prop
  | leaf (s t : X) : Fits bits work (.test s t) work
  | loop (s t : X) (l u : Y → Query X Y) (b : ℕ) :
    (∀ k, Fits bits work (l k) b) → (∀ k, Fits bits work (u k) b) →
    Fits bits work (.scan s t l u) (b + (3*bits+1))
end Query

def search (read : Y → X) : ℕ → X → X → Query X Y
  | 0, u, v => .test u v
  | d+1, u, v => .scan u v (fun k => search read d u (read k))
      (fun k => search read d (read k) v)

variable (read : Y → X)

theorem stack (work bits depth : ℕ) (u v : X) :
    Query.Fits bits work (search read depth u v) (work + depth*(3*bits+1)) := by
  induction depth generalizing u v with
  | zero => simp only [search,Nat.zero_mul,Nat.add_zero]; constructor
  | succ d ih =>
    rw [search,Nat.succ_mul,← add_assoc]
    exact .loop _ _ _ _ _ (fun _ => ih _ _) (fun _ => ih _ _)

def localTest (r : X → X → Prop) (u v : X) := u = v ∨ r u v

theorem sound (d : ℕ) (h : (search read d x t).holds (localTest r)) : ReflTransGen r x t := by
  induction d generalizing x t with
  | zero =>
    change x = t ∨ r x t at h
    rcases h with rfl|e
    · exact .refl
    · exact .single e
  | succ d ih =>
    rw [search,Query.holds] at h
    obtain ⟨k,l,u⟩ := h
    exact (ih l).trans (ih u)

theorem complete (cover : ∀ z, ReflTransGen r s z → ∃ k, read k = z)
    (d : ℕ) (start : ReflTransGen r s x) (w : Steps r x n t) (lt : n ≤ 2^d) :
    (search read d x t).holds (localTest r) := by
  induction d generalizing n x t with
  | zero =>
    change x = t ∨ r x t
    cases w with
    | start => exact .inl rfl
    | step p h =>
      have : 2^0 = (1:ℕ) := rfl
      cases p with
      | start => exact .inr h
      | step => omega
  | succ d ih =>
    obtain ⟨z,l,u⟩ := split w (min_le_right (2^d) n)
    have hz := start.trans l.walk
    obtain ⟨k,rfl⟩ := cover z hz
    rw [search,Query.holds]
    rw [pow_succ] at lt
    exact ⟨k,ih start l (by omega),ih hz u (by omega)⟩

/- The scan at every level is indexed by a single bit vector. Invalid
vectors are decoded as the empty independent set. -/
namespace Token
open scoped Classical in


theorem test {U : Type} (H : Graph U) (p q : H.Placement) : localTest H.Move p q ↔
    (∀ i, p.occ i = q.occ i) ∨ ∃ i j, H.edge i j ∧
      ∀ k, p.occ k + (if k = j then 1 else 0) = q.occ k + (if k = i then 1 else 0) := by
  apply or_congr _ Iff.rfl
  constructor
  · rintro rfl _; rfl
  · intro h; cases p; cases q; congr; exact funext h

variable {U : Type} [Fintype U] [DecidableEq U] (H : Graph U) [DecidableRel H.edge]

def decode (b : U → Bool) : H.Placement :=
  if h : ∀ i j, H.edge i j → (b i).toNat + (b j).toNat ≤ 1 then
    ⟨fun i => (b i).toNat,by intro i; cases b i <;> decide,h⟩
  else ⟨fun _ => 0,by simp,by simp⟩

omit [DecidableEq U] in
theorem cover (p : H.Placement) : ∃ k, decode H k = p := by
  let k := fun i => decide (p.occ i = 1)
  have read (i) : (k i).toNat = p.occ i := by
    have := p.bit i
    by_cases h : p.occ i = 1
    · simp [k,h]
    · simp [k,h]; omega
  have good : ∀ i j, H.edge i j → (k i).toNat + (k j).toNat ≤ 1 := by
    simpa only [read] using (show ∀ i j, H.edge i j → p.occ i + p.occ j ≤ 1 from p.indep)
  refine ⟨k,?_⟩
  unfold decode
  rw [dite_eq_left good]
  cases p
  congr
  exact funext read

theorem decide_slides (p q : H.Placement) (work : ℕ) :
    let n := Fintype.card U
    let tree := search (decode H) n p q
    (tree.holds (localTest H.Move) ↔ H.Reach p q) ∧
    Fintype.card (U → Bool) = 2^n ∧
    tree.Fits n work (work+n*(3*n+1)) := by
  refine ⟨⟨sound _ _,fun h => ?_⟩,by simp,stack _ _ _ _ _ _⟩
  obtain ⟨k,b,w⟩ := (sliding_bound H p q).mp h
  exact complete _ (s := p) (fun z _ => cover H z) _ .refl w b.le

end Token

namespace Logic
variable {W E : Type} (G : Board W E)

def test (s t : State W E) :=
  (s.v = t.v ∧ s.q = t.q ∧ ∀ e, s.h e = t.h e) ∨
  ((∀ e, s.h e = t.h e) ∧ s.q = t.q ∧ G.Ordinary s.h s.v t.v) ∨
  ∃ e, Board.AgreesOff e s.h t.h ∧ s.h e ≠ t.h e ∧
    s.v = G.port e (s.h e) ∧ t.v = G.port e (t.h e) ∧
    G.Available s.h s.v ∧ G.Available t.h t.v ∧ G.cost e (s.h e) ≤ s.q ∧
    t.q + G.cost e (s.h e) = s.q + G.cost e (t.h e)

theorem local_iff (s t) : localTest G.Step s t ↔ test G s t := by
  constructor
  · rintro (rfl|u)
    · exact .inl ⟨rfl,rfl,fun _ => rfl⟩
    cases u with
    | plain a => exact .inr (.inl ⟨fun _ => rfl,rfl,a⟩)
    | turn e a n l r p b => exact .inr (.inr ⟨e,a,n,rfl,rfl,l,r,p,b⟩)
  · rcases s with ⟨h,x,q⟩
    rcases t with ⟨k,y,r⟩
    simp only [test]
    rintro (⟨rfl,rfl,m⟩|⟨m,rfl,a⟩|⟨e,u,n,rfl,rfl,l,r,p,b⟩)
    · cases funext m; exact .inl rfl
    · cases funext m; exact .inr (.plain a)
    · exact .inr (.turn e u n l r p b)

abbrev Register (W E : Type) (b : ℕ) := W × (E → Bool) × Fin (2^b)
def readState (b : ℕ) (k : Register W E b) : State W E := ⟨k.2.1,k.1,k.2.2.val⟩

variable [Fintype W] [Fintype E]
theorem cards [DecidableEq E] (b : ℕ) :
    Fintype.card (Register W E b) ≤ 2^(Fintype.card W + Fintype.card E + b) := by
  simp only [Register,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    pow_add,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le)

omit [Fintype W] in
theorem total_fit (s : State W E) {b : ℕ} (source : s.q < 2^b)
    (prices : ∀ e i, G.cost e i < 2^b) :
    G.total s < 2^(b+Fintype.card E) := by
  have cap : ∑ e, G.gap s.h e ≤ Fintype.card E * 2^b := by
    have := Finset.sum_le_card_nsmul Finset.univ (G.gap s.h) (2^b)
      (fun e _ => by have := prices e true; have := prices e false; unfold Board.gap Board.peak; omega)
    simpa [Nat.nsmul_eq_mul] using this
  have h : (Fintype.card E + 1) * 2^b ≤ 2^Fintype.card E * 2^b :=
    Nat.mul_le_mul_right _ Nat.lt_two_pow_self
  rw [Nat.add_mul,Nat.one_mul] at h
  rw [Nat.add_comm b,pow_add]
  unfold Board.total
  omega

theorem decide_board [DecidableEq E] (s t : State W E) {b : ℕ} (source : s.q < 2^b)
    (prices : ∀ e i, G.cost e i < 2^b) (work : ℕ) :
    let d := Fintype.card W + Fintype.card E
    let bits := b + Fintype.card E
    let tree := search (readState bits) d s t
    (tree.holds (localTest G.Step) ↔ G.Walk s t) ∧
    Fintype.card (Register W E bits) ≤ 2^(d+bits) ∧
    tree.Fits (d+bits) work (work+d*(3*(d+bits)+1)) := by
  refine ⟨⟨sound _ _,fun h => ?_⟩,cards _,stack _ _ _ _ _ _⟩
  obtain ⟨k,bound,w⟩ := (mcl_bound G s t).mp h
  refine complete _ (s := s) ?_ _ .refl w ?_
  · intro z hz
    have eq := G.conservation hz
    have cap := total_fit G s source prices
    have bd : z.q < 2^(b+Fintype.card E) := by rw [eq] at cap; unfold Board.total at cap; omega
    exact ⟨(z.v,z.h,⟨_,bd⟩),rfl⟩
  · rw [pow_add]
    exact bound.le.trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)

end Logic
end Mobile.Space
