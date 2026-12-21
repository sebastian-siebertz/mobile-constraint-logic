module
public import Mobile.Examples
public import Mobile.Completeness

/-! # Small computations and checks on the assembled graph -/
@[expose] public section
namespace Mobile.Examples
open Space Board.Build

def vertices : Roster Bool := ⟨[false,true],by intro i; cases i <;> simp,by simp⟩
def oneEdge : Roster Unit := ⟨[()],by simp,by simp⟩

def segment : Graph Bool where
  edge a b := a ≠ b
  symm := Ne.symm
  loopless _ := not_not.mpr rfl

instance : DecidableRel segment.edge := fun i j => inferInstanceAs (Decidable (i ≠ j))

def endpoint (b : Bool) : segment.Placement :=
  ⟨fun i => if i = b then 1 else 0,by intro; split <;> decide,by
    intro i j h
    change i ≠ j at h
    split_ifs <;> first | decide | grind⟩

instance : DecidableRel Sliding.pair.edge := fun _ _ => isFalse id

instance : DecidableRel single.adj := fun _ _ => isFalse id

theorem concrete_slides :
    (single.reduce (by intro; decide +revert) start goal (by intro e b h; exact h.symm)
      (by intro e b h; exact h.symm)).yes :=
  (single.reduce_correct _ _ _ _ _).mp (.single example_step)

def tiny : Board Bool Empty where
  adj _ _ := False
  symm := id
  port e := nomatch e
  cost e := nomatch e
  positive e := nomatch e

instance : DecidableRel tiny.adj := fun _ _ => isFalse id

def emptyEdges : Roster Empty := ⟨[],fun i => i.elim,by simp⟩

def isolated (b : Bool) : State Bool Empty := ⟨fun _ => false,b,0⟩

end Mobile.Examples
