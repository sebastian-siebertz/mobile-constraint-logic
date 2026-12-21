module
public import Mobile.CompileBoard
public import Mobile.Graph
public import Mobile.Scale

@[expose] public section

/-!
# Size of the two constructions

All bounds below are polynomials with nonnegative integer coefficients.
The natural-number expressions do not rely on an asymptotic convention.
We count vertices in the actual graph type, including every private path
and every interlock. We also give bounds on the sum of endpoint costs
and the number of bits for a dense representation of the output.
-/

namespace Mobile.Board
open Finset
variable {W E : Type} (G : Board W E)

theorem core_card (A : Nat) (e : E) :
    Fintype.card (Build.Core G A e) ≤
      12*(A+G.cost e false) + 6*(A+G.cost e true) + 5 := by
  rw [← Interlock.vertex_count]
  exact Fintype.card_le_of_injective
    (fun p : Build.Core G A e => (⟨p.val,p.property.1⟩ :
      {vertex // Interlock.Inside (A+G.cost e false) (A+G.cost e true) vertex}))
    (fun _ _ h => Subtype.ext (congrArg (fun z : {w // Build.InLock G A e w} => z.val) h))

variable [Fintype W] [Fintype E]

theorem node_bound (A P K : Nat) (hk : ∀ e b, G.cost e b ≤ K) :
    Fintype.card (Build.Node G A P) ≤
      Fintype.card W * (2*P) + Fintype.card E * (18*(A+K)+5) := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
  apply Nat.add_le_add_left
  have h := Finset.sum_le_card_nsmul Finset.univ
    (fun e => Fintype.card (Build.Core G A e)) (18 * (A+K) + 5)
    (fun e _ => by have := G.core_card A e; have := hk e true; have := hk e false; omega)
  simpa only [Finset.card_univ,Nat.nsmul_eq_mul] using h

omit [Fintype W] in
theorem total_bound (K : Nat) (hk : ∀ e b, G.cost e b ≤ K) (s : State W E) :
    G.total s ≤ s.q + Fintype.card E * K := by
  have h := Finset.sum_le_card_nsmul Finset.univ
    (G.gap s.h) K (fun e _ => by
      unfold gap peak
      have := hk e true
      have := hk e false
      omega)
  unfold total
  rw [Finset.card_univ,Nat.nsmul_eq_mul] at h
  exact Nat.add_le_add_left h _

omit [Fintype W] in
theorem scale_bound (K C : Nat) (hk : ∀ e b, G.cost e b ≤ K) :
    G.scale C ≤ 1 + C + K := by
  have : Finset.univ.sup G.peak ≤ K := Finset.sup_le fun e _ => by
    unfold peak
    exact max_le (hk e true) (hk e false)
  unfold scale
  omega

omit [Fintype W] in
theorem unary_bound (K : Nat) (hk : ∀ e b, G.cost e b ≤ K) :
    (∑ e, (G.cost e false + G.cost e true)) ≤ Fintype.card E * (2*K) := by
  have h := Finset.sum_le_card_nsmul Finset.univ
    (fun e => G.cost e false + G.cost e true) (2*K)
    (fun e _ => by have := hk e true; have := hk e false; omega)
  simpa only [Finset.card_univ, Nat.nsmul_eq_mul] using h

end Mobile.Board

namespace Mobile.Compile
open Physical

/-- Natural-number versions of length, label bound and budget scale. -/
def channels (q n : Nat) := 2 * (n*(q*(q+1)+1)+1)
def amplitude (q n : Nat) := 3*q+1 + (n+1)*(6*q*(channels q n+1)+3*q)
def penalty (q n : Nat) := 2 + (channels q n+1)*amplitude q n

/-- Bounds for each board sort, maximum price, endpoint cash, total,
offset A and path capacity P. -/
def slots (q n : Nat) := (channels q n+2)*6
def priceCap (q n : Nat) := 6*penalty q n
def cashCap (q n : Nat) := 8*penalty q n
def conservedCap (q n : Nat) := cashCap q n + slots q n*priceCap q n
def offsetCap (q n : Nat) := 1 + conservedCap q n + priceCap q n
def pathCap (q n : Nat) := offsetCap q n + conservedCap q n

/-- Polynomial capacity for the entire output graph. The degree in n
is five. -/
def vertexCap (q n : Nat) :=
  slots q n*(2*pathCap q n) + slots q n*(18*(offsetCap q n+priceCap q n)+5)

variable (H : Words.Digraph) [DecidableRel H] (q n : Nat)

theorem channels_cast : (channels q n : Int) = Layout.count q n := by
  simp [Layout.count, channels]

theorem penalty_cast : (penalty q n : Int) = budget q n := by
  simp [penalty,amplitude,budget,bound,Layout.radius,channels_cast]

theorem compiled_length : (compiled H q n).length = channels q n := by
  have h := length_eq H q n (permissions H q n)
  rw [← channels_cast] at h
  exact Int.ofNat_inj.mp h

theorem board_size :
    Fintype.card (V (compiled H q n)) ≤ slots q n ∧
    Fintype.card (E (compiled H q n)) ≤ slots q n := by
  unfold slots
  rw [← compiled_length H q n]
  exact ⟨vertex_count _,edge_count _⟩

theorem price_bound (hq : 0 < q) (e : E (compiled H q n)) (b : Bool) :
    (graph H q n hq).cost e b ≤ priceCap q n := by
  have h := (costs H q n hq e b).2
  rw [← penalty_cast, Int.toNat_natCast] at h
  exact h

theorem cash_bound (hq : 0 < q) (z : Z)
    (ok : Allowed (compiled H q n) (vertex z)) :
    (cash (compiled H q n) (budget q n) z).toNat ≤ cashCap q n := by
  have := cash_upper _ (big H q n hq) z ok
  have := penalty_cast q n
  unfold cashCap
  omega


abbrev Configuration := State (V (compiled H q n)) (E (compiled H q n))

theorem unary_size (hq : 0 < q) :
    (∑ e, ((graph H q n hq).cost e false + (graph H q n hq).cost e true)) ≤
      slots q n * (2 * priceCap q n) :=
  ((graph H q n hq).unary_bound _ (price_bound H q n hq)).trans
    (Nat.mul_le_mul_right _ (board_size H q n).2)

theorem conserved_bound (hq : 0 < q) (s : Configuration H q n)
    (hs : s.q ≤ cashCap q n) :
    (graph H q n hq).total s ≤ conservedCap q n :=
  ((graph H q n hq).total_bound _ (price_bound H q n hq) s).trans
    (Nat.add_le_add hs (Nat.mul_le_mul_right _ (board_size H q n).2))

theorem offset_bound (hq : 0 < q) {C : Nat} (hc : C ≤ conservedCap q n) :
    (graph H q n hq).scale C ≤ offsetCap q n := by
  have := (graph H q n hq).scale_bound _ C (price_bound H q n hq)
  unfold offsetCap
  omega

theorem node_bound (hq : 0 < q) {C : Nat} (hc : C ≤ conservedCap q n) :
    let G := graph H q n hq
    let A := G.scale C
    Fintype.card (Board.Build.Node G A (A+C)) ≤ vertexCap q n := by
  intro G A
  have a : A ≤ offsetCap q n := offset_bound H q n hq hc
  have p : A + C ≤ pathCap q n := Nat.add_le_add a hc
  apply (G.node_bound A (A+C) _ (price_bound H q n hq)).trans
  exact Nat.add_le_add
    (Nat.mul_le_mul (board_size H q n).1 (Nat.mul_le_mul_left 2 p))
    (Nat.mul_le_mul (board_size H q n).2 (by omega))

theorem output_size (hq : 0 < q) (s : Configuration H q n) (hs : s.q ≤ cashCap q n) :
    let G := graph H q n hq
    let C := G.total s
    let A := G.scale C
    Fintype.card (Board.Build.Node G A (A+C)) ≤ vertexCap q n :=
  node_bound H q n hq (conserved_bound H q n hq s hs)

/-- Number of bits in a dense adjacency matrix and two incidence vectors.
This coarse bound does not require the proof of outerplanarity. -/
theorem dense_output (hq : 0 < q) (s : Configuration H q n) (hs : s.q ≤ cashCap q n) :
    let G := graph H q n hq
    let C := G.total s
    let A := G.scale C
    let m := Fintype.card (Board.Build.Node G A (A+C))
    m*m + 2*m ≤ vertexCap q n * vertexCap q n + 2*vertexCap q n := by
  have h := output_size H q n hq s hs
  exact Nat.add_le_add (Nat.mul_le_mul h h) (Nat.mul_le_mul_left 2 h)

end Mobile.Compile
