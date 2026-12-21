module
public import Mobile.Assembly
public import Mobile.Loading
public import Mobile.Outer
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod

/-! # The finite token graph

Private path vertices include position zero, the shared port. Each edge has
a disjoint copy of the exact interlock interior. The two ports are identified
by the embedding `embed`.
-/
@[expose] public section
noncomputable section
namespace Mobile.Board.Build
open Interlock Sum
open scoped Classical
variable {W E : Type} (G : Board W E) (A P : ℕ)

def CapL (e : E) := A + G.cost e false
def CapR (e : E) := A + G.cost e true
abbrev InLock (e : E) := Inside (CapL G A e) (CapR G A e)
abbrev Core (e : E) := {vertex : Interlock.V // InLock G A e vertex ∧ interior vertex = 1}

instance coreFintype (e : E) : Fintype (Core G A e) :=
  Fintype.ofInjective
    (fun p : Core G A e => (⟨p.val,p.property.1⟩ : {vertex // InLock G A e vertex}))
    (fun _ _ h => Subtype.ext (congrArg (fun z : {w // InLock G A e w} => z.val) h))

abbrev Node := (W × Fin (2*P)) ⊕ (Σ e : E, Core G A e)

variable (hp : 0 < P)

def portId (w : W) : Node G A P := inl (w,⟨0,by omega⟩)

def embed (e : E) (vertex : V) : Node G A P :=
  if h : InLock G A e vertex ∧ interior vertex = 1 then inr ⟨e,⟨vertex,h⟩⟩
  else portId G A P hp (G.port e (decide (vertex = V.y)))

@[simp] theorem embed_core (e : E) (vertex : Core G A e) :
    embed G A P hp e vertex.val = inr ⟨e,vertex⟩ := by
  simp [embed, vertex.property]

@[simp] theorem embed_side (e : E) (b : Bool) :
    embed G A P hp e (side b) = portId G A P hp (G.port e b) := by
  cases b <;> simp [side,embed,interior]

inductive Link : Node G A P → Node G A P → Prop
  | path (w : W) (i j : Fin (2*P)) (step : i.val+1 = j.val ∨ j.val+1 = i.val) :
      Link (inl (w,i)) (inl (w,j))
  | plain (w z : W) (ne : w ≠ z) (adj : G.adj w z) :
      Link (portId G A P hp w) (portId G A P hp z)
  | lock (e : E) (p q : V) (ip : InLock G A e p) (iq : InLock G A e q)
      (adj : Adj p q) (ne : embed G A P hp e p ≠ embed G A P hp e q) :
      Link (embed G A P hp e p) (embed G A P hp e q)

def graph : Graph (Node G A P) where
  edge := Link G A P hp
  symm := by
    intro i j rel
    cases rel with
    | path w i j st => exact .path w j i st.symm
    | plain w z n a => exact .plain z w n.symm (G.symm a)
    | lock e p q ip iq ad n => exact .lock e q p iq ip ad.rev n.symm
  loopless := by
    suffices ∀ i j, Link G A P hp i j → i ≠ j from fun i a => this i i a rfl
    intro i j rel
    cases rel with
    | path w i j st => simp; omega
    | plain w z n _ => simp [portId,n]
    | lock _ _ _ _ _ _ n => exact n

end Mobile.Board.Build
