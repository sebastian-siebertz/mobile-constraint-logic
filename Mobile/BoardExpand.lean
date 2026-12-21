module
public import Mobile.Model
public import Mobile.Subdivision

@[expose] public section
/-! # Weighted edge expansion

Replace every edge by a path with one trough, including one-sided paths
with the trough at a leaf. The proof uses the coordinate "directed i"
of the local path semantics. -/
namespace Mobile.Stretch
open Subdivision
variable {V E : Type} (G : Board V E)

def size (e : E) : Int := (G.cost e false:Int) + G.cost e true - 2
def dip (e : E) : Int := (G.cost e false:Int) - 1
abbrev W := V ⊕ {p : E × Int // 0 < p.2 ∧ p.2 < size G p.1}
abbrev F := {p : E × Int // 0 ≤ p.2 ∧ p.2 < size G p.1}

def place (e : E) (i : Int) : W G :=
  if ok : 0 < i ∧ i < size G e then .inr ⟨(e,i),ok⟩
  else .inl (G.port e (decide (i = size G e)))

def endPos (f : F G) (b : Bool) : Int := f.val.2 + if b then 1 else 0

def localCost (e : E) (k : Int) (b : Bool) :=
  if b then rightCost (dip G e) k else leftCost (dip G e) k

def stretch : Board (W G) (F G) where
  adj x y := ∃ u v, x = .inl u ∧ y = .inl v ∧ G.adj u v
  symm := by rintro _ _ ⟨u,v,x,y,a⟩; exact ⟨v,u,y,x,G.symm a⟩
  port f b := place G f.val.1 (endPos G f b)
  cost f b := (localCost G f.val.1 f.val.2 b).toNat
  positive := by
    intro f b
    cases b <;> simp [localCost,leftCost,rightCost] <;> split <;> omega

theorem costs (f : F G) :
    ((stretch G).cost f false = 2 ∧ (stretch G).cost f true = 1) ∨
    ((stretch G).cost f false = 1 ∧ (stretch G).cost f true = 2) := by
  simp [stretch,localCost,leftCost,rightCost]; split <;> simp

structure Proper : Prop where
  pos : ∀ e, 0 < size G e
  ne : ∀ e, G.port e false ≠ G.port e true

def liftHead (h : E → Bool) (f : F G) := h f.val.1

def encode (s : State V E) : State (W G) (F G) :=
  ⟨liftHead G s.h,.inl s.v,s.q⟩

end Mobile.Stretch
