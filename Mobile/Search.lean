module
public import Mobile.Simulation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod

/-! # Explicit search bounds

Count only configurations reachable from the fixed source. Induction on
a walk keeps a finite set of codes, with a short route to each code.
Revisiting a code reuses that route rather than increasing the bound.
-/
@[expose] public section
namespace Mobile
open Relation Finset
variable {X Y : Type}

inductive Steps (r : X → X → Prop) (s : X) : ℕ → X → Prop
  | start : Steps r s 0 s
  | step {n x y} : Steps r s n x → r x y → Steps r s (n+1) y

theorem Steps.walk {r : X → X → Prop} {s t n} (p : Steps r s n t) : ReflTransGen r s t := by
  induction p with
  | start => exact .refl
  | step _ e ih => exact ih.tail e

theorem bounded [Fintype Y] (r : X → X → Prop) (s t : X) (code : X → Y)
    (inj : ∀ a b, ReflTransGen r s a → ReflTransGen r s b → code a = code b → a = b) :
    ReflTransGen r s t ↔ ∃ n < Fintype.card Y, Steps r s n t := by
  classical
  refine ⟨fun w => ?_,fun ⟨_,_,p⟩ => p.walk⟩
  have aux {x} (path : ReflTransGen r s x) :
      ∃ S : Finset Y, code x ∈ S ∧ ∀ z, ReflTransGen r s z → code z ∈ S →
        ∃ n < S.card, Steps r s n z := by
    induction path with
    | refl =>
      refine ⟨{code s},mem_singleton_self _,fun z h m => ?_⟩
      have := inj z s h .refl (mem_singleton.mp m)
      subst z
      exact ⟨0,by simp,.start⟩
    | @tail x y prior last ih =>
      obtain ⟨S,hx,short⟩ := ih
      by_cases existsCode : code y ∈ S
      · exact ⟨S,existsCode,short⟩
      refine ⟨insert (code y) S, mem_insert_self _ _, fun z hz m => ?_⟩
      rw [card_insert_of_notMem existsCode]
      rcases mem_insert.mp m with eq|old
      · obtain ⟨n,lt,p⟩ := short x prior hx
        have := inj z y hz (prior.tail last) eq
        subst z
        exact ⟨n+1,by omega,p.step last⟩
      · obtain ⟨n,lt,p⟩ := short z hz old
        exact ⟨n,by omega,p⟩
  obtain ⟨S,ht,h⟩ := aux w
  obtain ⟨n,lt,p⟩ := h t w ht
  exact ⟨n,lt_of_lt_of_le lt (card_le_univ S),p⟩

theorem mcl_bound {V E : Type} [Fintype V] [Fintype E] (G : Board V E) (s t : State V E) :
    G.Walk s t ↔ ∃ n < Fintype.card V * 2 ^ Fintype.card E, Steps G.Step s n t := by
  classical
  have h := bounded G.Step s t (fun p => (p.v,p.h)) (by
    rintro ⟨h,x,q⟩ ⟨k,y,r⟩ a b e
    have eq := (G.conservation a).symm.trans (G.conservation b)
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    simp [Board.total] at eq
    rw [eq])
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool] using h

theorem sliding_bound {U : Type} [Fintype U] (H : Graph U) (s t : H.Placement) :
    H.Reach s t ↔ ∃ n < 2 ^ Fintype.card U, Steps H.Move s n t := by
  classical
  have h := bounded H.Move s t (fun p u => decide (p.occ u = 1)) (by
    rintro ⟨f,b,_⟩ ⟨g,c,_⟩ _ _ e
    have eq : f = g := by
      funext i
      have h := congrFun e i
      simp only [decide_eq_decide] at h
      have := b i
      have := c i
      omega
    subst g
    rfl)
  simpa only [Fintype.card_fun,Fintype.card_bool] using h
end Mobile
