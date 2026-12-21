module
public import Mobile.Decision

/-! # Register sizes in the decision procedures

The local tests scan the input arrays. The sliding test has three vertex
indices and compares two sums of bits. The logic test loops over an edge
and scans a second edge for availability and agreement. Its only arithmetic
uses one budget and one fee per side. Counts are in bits in the depth-first
register model, excluding the read-only instance.
-/
@[expose] public section
namespace Mobile.Space

theorem id_width (n : ℕ) : n < 2^n := Nat.lt_two_pow_self

def scratch (n : ℕ) := 12*(n+1)
def limit (n : ℕ) := scratch n + n*(3*n+1)

namespace Token
variable {U : Type} [Fintype U] (H : Graph U)

/-- Two sets, three indices, two two-bit sums and control bits. -/
theorem registers (p q : H.Placement) (i : U) (x y : Bool) :
    let n := Fintype.card U
    p.occ i + x.toNat < 2^2 ∧ q.occ i + y.toNat < 2^2 ∧
    2*n + 3*n + 2*2 + 4 ≤ scratch n := by
  have := p.bit i
  have := q.bit i
  cases x <;> cases y <;> simp [scratch] <;> omega

theorem membership [DecidableEq U] [DecidableRel H.edge] (xs : Roster U) (s t : H.Placement) :
    let n := Fintype.card U
    (decideReach H xs s t = true ↔ H.Reach s t) ∧
    Fintype.card (U → Bool) = 2^n ∧
    (search (decode H) n s t).Fits n (scratch n) (limit n) :=
  ⟨correct H xs s t,(decide_slides H s t _).2⟩

end Token

namespace Logic
variable {W E : Type} [Fintype E] (G : Board W E)

/-- The extra high bit suffices for both sums in a turn test. -/
theorem sums {b : ℕ} (prices : ∀ e i, G.cost e i < 2^b)
    (r : Register W E (b+Fintype.card E)) (e : E) (i : Bool) :
    (readState _ r).q + G.cost e i < 2^(b+Fintype.card E+1) := by
  have := r.2.2.isLt
  have fee := (prices e i).trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.le_add_right b (Fintype.card E)))
  rw [pow_succ]
  simp only [readState]
  omega

theorem registers (v e b : ℕ) :
    let n := v + e + (b+e)
    2*n + 2*e + 2*(b+e+1) + 6 ≤ scratch n := by
  unfold scratch
  omega

theorem encodable {b : ℕ} (u : State W E) (h : u.q < 2^b) :
    ∃ r : Register W E (b+Fintype.card E), readState _ r = u :=
  ⟨(u.v,u.h,⟨u.q,h.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))⟩),rfl⟩

theorem membership [Fintype W] [DecidableEq W] [DecidableEq E] [DecidableRel G.adj]
    (vs : Roster W) (es : Roster E) {b : ℕ} (s t : State W E)
    (source : s.q < 2^b) (goal : t.q < 2^b) (prices : ∀ e i, G.cost e i < 2^b) :
    let d := Fintype.card W + Fintype.card E
    let bits := b + Fintype.card E
    let n := d + bits
    (decideReach G vs es b s t = true ↔ G.Walk s t) ∧
    (∃ r, readState bits r = s) ∧ (∃ r, readState bits r = t) ∧
    Fintype.card (Register W E bits) ≤ 2^n ∧
    (search (readState bits) d s t).Fits n (scratch n) (scratch n+d*(3*n+1)) ∧
    scratch n+d*(3*n+1) ≤ limit n := by
  refine ⟨correct G vs es s t source prices,encodable _ source,encodable _ goal,
    cards _,stack _ _ _ _ _ _,?_⟩
  exact Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right _ (Nat.le_add_right ..))

end Logic
end Mobile.Space
