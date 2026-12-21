module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation

/-! Mobile constraint logic (§2). A bit chooses one of the two ends of each
weighted edge. The step relation includes both availability tests. -/
@[expose] public section
namespace Mobile
open Finset Relation

structure Board (V E : Type) where
  adj : V → V → Prop
  symm : ∀ {x y}, adj x y → adj y x
  port : E → Bool → V
  cost : E → Bool → ℕ
  positive : ∀ e b, 0 < cost e b

structure State (V E : Type) where
  h : E → Bool
  v : V
  q : ℕ

namespace Board
variable {V E : Type} (G : Board V E)

def Available (h : E → Bool) (x : V) :=
  ∀ e b, G.port e b = x → h e = b

def Ordinary (h : E → Bool) (x y : V) :=
  G.Available h x ∧ G.Available h y ∧ G.adj x y

def AgreesOff (e : E) (h k : E → Bool) := ∀ f, f ≠ e → h f = k f

inductive Step : State V E → State V E → Prop
  | plain {h x y q} : G.Ordinary h x y → Step ⟨h,x,q⟩ ⟨h,y,q⟩
  | turn {h k q r} (e : E) : AgreesOff e h k → h e ≠ k e →
      G.Available h (G.port e (h e)) → G.Available k (G.port e (k e)) →
      G.cost e (h e) ≤ q → r + G.cost e (h e) = q + G.cost e (k e) →
      Step ⟨h,G.port e (h e),q⟩ ⟨k,G.port e (k e),r⟩

abbrev Walk := ReflTransGen G.Step

theorem reversible {s t} (p : G.Step s t) : G.Step t s := by
  cases p with
  | plain a => exact .plain ⟨a.2.1, a.1, G.symm a.2.2⟩
  | turn e a n u v _ _ =>
    exact .turn e (fun f b => (a f b).symm) (Ne.symm n) v u (by omega) (by omega)

def peak (e : E) := max (G.cost e true) (G.cost e false)
def gap (h : E → Bool) (e : E) := G.peak e - G.cost e (h e)

theorem gap_add (h : E → Bool) (e : E) : G.gap h e + G.cost e (h e) = G.peak e := by
  unfold gap peak
  cases h e <;> omega

variable [Fintype E]
def total (s : State V E) := s.q + ∑ e, G.gap s.h e

theorem balance {h k : E → Bool} (e : E) (a : AgreesOff e h k) (q r : ℕ) :
    G.total ⟨h,G.port e (h e),q⟩ = G.total ⟨k,G.port e (k e),r⟩ ↔
      r + G.cost e (h e) = q + G.cost e (k e) := by
  classical
  have he : ∑ f ∈ univ.erase e, G.gap h f = ∑ f ∈ univ.erase e, G.gap k f :=
    sum_congr rfl fun f hf => by unfold gap; rw [a f (mem_erase.mp hf).1]
  simp only [total]
  have := G.gap_add h e
  have := G.gap_add k e
  have := sum_erase_add univ (G.gap h) (mem_univ e)
  have := sum_erase_add univ (G.gap k) (mem_univ e)
  omega

theorem conservation {s t} (w : G.Walk s t) : G.total s = G.total t := by
  induction w with
  | refl => rfl
  | tail _ p ih =>
    apply ih.trans
    cases p with
    | plain => rfl
    | turn e a _ _ _ _ eq => exact (G.balance e a _ _).mpr eq

theorem payment [DecidableEq E] (s : State V E) (e : E) :
    G.cost e (s.h e) ≤ s.q ↔
    G.peak e + ∑ f ∈ univ.erase e, G.gap s.h f ≤ G.total s := by
  unfold total
  have := G.gap_add s.h e
  have := sum_erase_add univ (G.gap s.h) (mem_univ e)
  omega

omit [Fintype E] in
omit [Fintype E] in
theorem ordinary_walk {h x y} (q : ℕ) (p : ReflTransGen (G.Ordinary h) x y) :
    G.Walk ⟨h,x,q⟩ ⟨h,y,q⟩ := by
  induction p with
  | refl => exact .refl
  | tail _ a ih => exact ih.tail (.plain a)

end Board
end Mobile
