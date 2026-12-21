module
public import Mobile.Recovery

/-! # The simulation theorem with explicit local implementation obligations

The target relation below is ordinary single-token sliding on independent
sets of a finite graph. The hypotheses on an implementation concern bin
counts, individual edges and the intended local loading and transfer routines.
GraphAssembly and Routines instantiate them on the finite graph.
-/
@[expose] public section
namespace Mobile
open Relation Finset Sum

structure Graph (U : Type) where
  edge : U → U → Prop
  symm : ∀ {i j}, edge i j → edge j i
  loopless : ∀ i, ¬edge i i

variable {U V E : Type}

namespace Graph
variable (H : Graph U)

structure Placement where
  occ : U → ℕ
  bit : ∀ i, occ i ≤ 1
  indep : ∀ i j, H.edge i j → occ i + occ j ≤ 1

open scoped Classical in
def Along (P Q : H.Placement) (i j : U) :=
  H.edge i j ∧ ∀ u, P.occ u + (if u = j then 1 else 0) =
    Q.occ u + (if u = i then 1 else 0)

def Move (P Q : H.Placement) := ∃ i j, H.Along P Q i j
abbrev Reach := ReflTransGen H.Move

theorem reverse {P Q} (w : H.Reach P Q) : H.Reach Q P := by
  induction w with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨i,j,e,m⟩ := step
    exact ih.head ⟨j,i,H.symm e,fun u => (m u).symm⟩

end Graph

variable [Fintype U]
/- The accounting equation says precisely that every bin has fixed capacity.
For an interlock the capacity includes the baseline. -/
open scoped Classical in
structure Accounting (H : Graph U) (V E : Type) where
  bin : U → V ⊕ E
  cap : V ⊕ E → ℕ
  view : H.Placement → Frame V E
  ok : H.Placement → Prop
  balance : ∀ P, ok P → ∀ b,
    (view P).free b + ∑ u ∈ univ.filter (fun u => bin u = b), P.occ u = cap b

namespace Accounting
variable {H : Graph U} (D : Accounting H V E)
theorem transfer {P Q i j} (a : D.ok P) (b : D.ok Q) (m : H.Along P Q i j) :
    Board.Transfer (D.view P) (D.view Q) (D.bin j) (D.bin i) := by
  classical
  intro k
  let S := univ.filter (fun u => D.bin u = k)
  have eq := sum_congr (s₁ := S) rfl (fun u _ => m.2 u)
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq'] at eq
  simp only [S,mem_filter,mem_univ,true_and] at eq
  have := D.balance P a k
  have := D.balance Q b k
  simp only [eq_comm (a := k)]
  omega
end Accounting

namespace Board
variable [Fintype V] [Fintype E]
variable (G : Board V E) (H : Graph U) (C A : ℕ)

def Admissible (s : State V E) := G.total s = C ∧ G.Available s.h s.v

/-- Sufficient local conditions on a graph with one bin per private path and
one per interlock interior. 'neutral' clears e with d units left at x. -/
structure Implementation extends Accounting H V E where
  encode : State V E → H.Placement
  neutral : (E → Bool) → E → V → ℕ → H.Placement
  standard : ∀ s, G.Admissible C s → ok (encode s) ∧ G.Encodes A s (view (encode s))
  invariant : ∀ P Q, ok P → H.Move P Q → ok Q
  capacity : ∀ P, ok P → G.Bound (view P)
  fixedHead : ∀ P Q, ok P → H.Move P Q → ∀ e,
    ¬ G.OpenAt A (view P) e → ¬ G.OpenAt A (view Q) e → (view P).h e = (view Q).h e
  gate : ∀ P Q, ok P → H.Move P Q → ∀ e,
    G.Closed A (view P) → G.OpenAt A (view Q) e →
      G.Available (view P).h (G.port e ((view P).h e))
  localEdge : ∀ P Q i j, ok P → H.Along P Q i j →
    G.Closed A (view P) → G.Closed A (view Q) →
      G.owner (view P).h (bin i) = G.owner (view P).h (bin j) ∨
      G.Ordinary (view P).h (G.owner (view P).h (bin i)) (G.owner (view P).h (bin j))
  paths : ∀ h x y q, G.total ⟨h,x,q⟩ = C → G.Ordinary h x y → A + q ≤ A + C →
    H.Reach (encode ⟨h,x,q⟩) (encode ⟨h,y,q⟩)
  unload : ∀ (h : E → Bool) e q, let x := G.port e (h e)
    G.Admissible C ⟨h,x,q⟩ → A + G.cost e (h e) ≤ A + q →
      H.Reach (encode ⟨h,x,q⟩) (neutral h e x (q - G.cost e (h e)))
  across : ∀ h k e d, AgreesOff e h k → h e ≠ k e →
    G.Available h (G.port e (h e)) → G.Available k (G.port e (k e)) →
    d + (A + G.cost e (k e)) ≤ A + C →
    H.Reach (neutral h e (G.port e (h e)) d) (neutral k e (G.port e (k e)) d)

variable {G H C A} (D : G.Implementation H C A)
include D

omit [Fintype V] in
theorem Implementation.project {P Q} (ok : D.ok P) (r : H.Reach P Q) :
    D.ok Q ∧ ReflTransGen (G.Slide A) (D.view P) (D.view Q) := by
  induction r with
  | refl => exact ⟨ok,.refl⟩
  | @tail X Y _ m ih =>
    have ok' := D.invariant X Y ih.1 m
    have rev : H.Move Y X := by
      obtain ⟨i,j,e,move⟩ := m
      exact ⟨j,i,H.symm e,fun u => (move u).symm⟩
    refine ⟨ok',ih.2.tail ⟨D.capacity Y ok', D.fixedHead X Y ih.1 m,
      D.gate X Y ih.1 m, fun e a b => D.gate Y X ok' rev e b a, ?_⟩⟩
    obtain ⟨i,j,h⟩ := m
    refine ⟨D.bin j,D.bin i,D.toAccounting.transfer ih.1 ok' h,?_⟩
    intro c c'
    rcases D.localEdge X Y i j ih.1 h c c' with eq|a
    · exact .inl eq.symm
    · exact .inr ⟨a.2.1,a.1,G.symm a.2.2⟩

omit [Fintype V] in
theorem Implementation.step {s z} (hs : G.total s = C) (m : G.Step s z) :
    H.Reach (D.encode s) (D.encode z) := by
  have hz := (G.conservation (.single m)).symm.trans hs
  cases m with
  | @plain h x y q a =>
    exact D.paths h x y q hs a (by simp only [total] at hs; omega)
  | @turn h k q r e off diff a b pay eq =>
    have fit : r ≤ C := by simp only [total] at hz; omega
    have out := D.unload h e q ⟨hs,a⟩ (by omega)
    have back := D.unload k e r ⟨hz,b⟩ (by omega)
    have same : r - G.cost e (k e) = q - G.cost e (h e) := by omega
    rw [same] at back
    exact out.trans ((D.across h k e _ off diff a b (by omega)).trans (H.reverse back))

theorem Implementation.equivalence {s z} (scale : C < A)
    (hs : G.Admissible C s) (hz : G.Admissible C z) :
    G.Walk s z ↔ H.Reach (D.encode s) (D.encode z) := by
  constructor
  · intro w
    clear hz
    induction w with
    | refl => exact .refl
    | tail path m ih => exact ih.trans (D.step ((G.conservation path).symm.trans hs.1) m)
  · intro path
    obtain ⟨ok,start⟩ := D.standard s hs
    exact recover start (D.standard z hz).2 (hs.1.symm ▸ scale : G.total s < A)
      (D.project ok path).2

end Board
end Mobile
