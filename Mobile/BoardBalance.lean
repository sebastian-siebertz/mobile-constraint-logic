module
public import Mobile.BoardSplice
public import Mobile.SmallStrip

/-! # The conserved total after appending and expanding pendants

Subdividing a weighted edge increases the conserved total by the smaller
of its two costs minus one, regardless of orientation. This lets us verify
the equality of the two totals even when there is no walk between them.
-/
@[expose] public section
noncomputable section
namespace Mobile
open Finset
variable {V E : Type} [Fintype E] (G : Board V E)

namespace Pendant
open Sum

theorem total (x : V) (Q : Bool → ℕ) (hq : ∀ i, 2 ≤ Q i)
    (h : E → Bool) (i : Bool) :
    (board G x Q hq).total (start h i) = G.total ⟨h,x,Q i⟩ := by
  have a := hq false
  have b := hq true
  unfold Board.total
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  have same (e : E) : (board G x Q hq).gap (start (V:=V) h i).h (inl e) = G.gap h e := rfl
  simp only [same]
  cases i <;> simp [Board.gap,Board.peak,start,aim,board,cost] <;> omega

end Pendant
namespace Stretch
open Subdivision

def unitGap (d : ℤ) (b : Bool) (k : ℕ) : ℕ :=
  if (k:ℤ) < d then if b then 1 else 0 else if b then 0 else 1

theorem unit_sum (d : ℤ) (b : Bool) (n : ℕ) :
    (∑ k ∈ range n, unitGap d b k) = if b then min n d.toNat else n-d.toNat := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    unfold unitGap
    cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;>
      split <;> omega

omit [Fintype E] in
theorem gap_end (h : E → Bool) (e : E) :
    (∑ j : Fin (size G e).toNat, unitGap (dip G e) (h e) j.val) =
      G.gap h e + (min (G.cost e false) (G.cost e true)-1) := by
  rw [Fin.sum_univ_eq_sum_range,unit_sum]
  have := G.positive e false
  have := G.positive e true
  unfold size dip Board.gap Board.peak
  cases h e <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> omega

theorem total (s : State V E) :
    (stretch G).total (encode G s) =
      G.total s + ∑ e, (min (G.cost e false) (G.cost e true)-1) := by
  let g : (Σ e, Fin (size G e).toNat) → ℕ :=
    fun p => unitGap (dip G p.1) (s.h p.1) p.2.val
  have eq (f : F G) : (stretch G).gap (liftHead G s.h) f = g (edgeEquiv G f) := by
    have := f.property
    simp only [Board.gap,Board.peak,liftHead,stretch,localCost,leftCost,rightCost,
      g,edgeEquiv,Equiv.coe_fn_mk,unitGap]
    rw [Int.toNat_of_nonneg this.1]
    by_cases dir : f.val.2 < dip G f.val.1 <;> cases s.h f.val.1 <;> simp [dir]
  unfold Board.total
  simp only [encode,Fintype.sum_equiv (edgeEquiv G) _ g eq,Fintype.sum_sigma g]
  unfold g
  simp only [gap_end,Finset.sum_add_distrib,add_assoc]

omit [Fintype E] in
theorem ends (ok : Proper G) (f : F G) :
    (stretch G).port f false ≠ (stretch G).port f true := by
  intro eq
  have p := f.property
  change place G f.val.1 (endPos G f false) = place G f.val.1 (endPos G f true) at eq
  cases loc : place G f.val.1 (endPos G f true) with
  | inl v =>
    exact ok.ne _ ((trace_port ok (eq.trans loc)).2.trans (trace_port ok loc).2.symm)
  | inr v =>
    rw [loc] at eq
    simp only [place,endPos,ite_true,ite_false,Bool.false_eq_true] at eq loc
    split at eq <;> try contradiction
    split at loc <;> try contradiction
    have := congrArg (fun w : Mid G => w.val.2)
      ((Sum.inr.inj eq).trans (Sum.inr.inj loc).symm)
    simp at this

theorem size_bound [Fintype V] (K : ℕ) (cap : ∀ e b, G.cost e b ≤ K) :
    Fintype.card (W G) ≤ Fintype.card V + Fintype.card E*(2*K) ∧
    Fintype.card (F G) ≤ Fintype.card E*(2*K) := by
  rw [vertex_count,edge_count]
  have hi (e : E) : (size G e).toNat ≤ 2*K := by
    have := cap e false
    have := cap e true
    unfold size
    omega
  have h := Finset.sum_le_card_nsmul univ (fun e => (size G e).toNat) (2*K)
    (fun e _ => hi e)
  rw [card_univ,Nat.nsmul_eq_mul] at h
  exact ⟨Nat.add_le_add (Nat.le_refl _) ((sum_le_sum
    (fun e _ => show (size G e - 1).toNat ≤ (size G e).toNat by omega)).trans h),h⟩

end Stretch
end Mobile
