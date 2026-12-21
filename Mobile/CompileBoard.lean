module
public import Mobile.Compile
public import Mobile.BoardBudget
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# The compiled physical board

Every physical vertex and weighted edge has a short address in a six-row
rectangle. Enumerating this rectangle suffices to enumerate each type.
We specialize the labels, penalty and off-cut payments to the compiled
program for the word problem.
-/

namespace Mobile.Physical
open Score Zigzag

variable (P : Program)

abbrev Rectangle := Fin (P.length+2) × Fin 6

def position (i : Rectangle P) : Pair := (i.1.val,(i.2.val : Int)-2)

private theorem covers (x : Pair) (h : Allowed P x) : ∃ i, position P i = x := by
  unfold Allowed Program.scan at h
  simp only at h
  refine ⟨(⟨x.1.toNat,by omega⟩,⟨(x.2+2).toNat,by omega⟩),?_⟩
  apply Prod.ext <;> simp only [position] <;> omega

instance decAllowed (x : Pair) : Decidable (Allowed P x) := by
  unfold Allowed
  infer_instance

instance decEdgeAt (x : Pair) : Decidable (EdgeAt P x) := by
  unfold EdgeAt
  infer_instance

def vertexAt (i : Rectangle P) : V P :=
  if h : Allowed P (position P i) then ⟨_,h⟩
  else ⟨(0,0),by have := P.scan.length; simp only [Allowed]; omega⟩

def edgeAt (i : Rectangle P) : E P :=
  if h : EdgeAt P (position P i) then ⟨_,h⟩
  else ⟨(0,0),by have := P.scan.length; simp only [EdgeAt,Allowed]; omega⟩

theorem vertex_surjective : Function.Surjective (vertexAt P) := by
  rintro ⟨x,h⟩
  obtain ⟨i,rfl⟩ := covers P x h
  exact ⟨i,by simp [vertexAt,h]⟩

theorem edge_surjective : Function.Surjective (edgeAt P) := by
  rintro ⟨x,h⟩
  obtain ⟨i,rfl⟩ := covers P x h.1
  exact ⟨i,by simp [edgeAt,h]⟩

instance vertices : Fintype (V P) := Fintype.ofSurjective _ (vertex_surjective P)
instance edges : Fintype (E P) := Fintype.ofSurjective _ (edge_surjective P)

theorem vertex_count : Fintype.card (V P) ≤ (P.length+2)*6 := by
  simpa [Rectangle,Fintype.card_prod] using Fintype.card_le_of_surjective _ (vertex_surjective P)

theorem edge_count : Fintype.card (E P) ≤ (P.length+2)*6 := by
  simpa [Rectangle,Fintype.card_prod] using Fintype.card_le_of_surjective _ (edge_surjective P)

/-- No agent in physical coordinates needs more than 8D budget units.
Only the position being in range is required here. -/
theorem cash_upper {D : Int} (large : Large P D) (z : Z)
    (ok : Allowed P (vertex z)) : cash P D z ≤ 8*D := by
  have h := raw_margin large z
  have hb := value_bound large ok
  have d := large.pos
  have hl (l : List Int) : 0 ≤ (l.map (loss D z.w)).sum := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.map_cons,List.sum_cons]
      unfold loss at *
      split <;> omega
  have hz : value P D (z.h,0) ≤ 0 := by
    simp only [value,ite_true]
    split <;> omega
  have := hl (indices P.length)
  have he := split_sum P D z
  unfold totalLoss at he
  unfold cash
  omega

end Mobile.Physical

namespace Mobile.Compile
open Physical

variable (H : Words.Digraph) [DecidableRel H] (q n : Nat)

/-- The off-cut predicate reads only the length and table, never itself. -/
def permissions : Other :=
  Physical.other (program H q n (fun _ _ _ _ => False)) (budget q n)

def compiled := program H q n (permissions H q n)

theorem off : (compiled H q n).other = Physical.other (compiled H q n) (budget q n) := rfl

theorem big (hq : 0 < q) : Large (compiled H q n) (budget q n) := by
  refine ⟨bound q n,bound_nonneg q n,?_,?_⟩
  · unfold compiled budget
    rw [length_eq]
    omega
  · intro j hj s
    obtain ⟨hl,hr,hf⟩ := small H q n (permissions H q n) hq j hj s
    exact ⟨hl.1,hl.2,hr.1,hr.2,hf.1,hf.2⟩

def code : Encoding H q n (compiled H q n) := encoding H q n (permissions H q n)

def graph (hq : 0 < q) : Board (V (compiled H q n)) (E (compiled H q n)) :=
  board (compiled H q n) (budget q n) (big H q n hq)

theorem costs (hq : 0 < q) (e : E (compiled H q n)) (b : Bool) :
    2 ≤ (graph H q n hq).cost e b ∧ (graph H q n hq).cost e b ≤ 6*(budget q n).toNat := by
  have := price_bound (big H q n hq) e b
  have := budget_two q n
  change 2 ≤ (price _ _ e b).toNat ∧ (price _ _ e b).toNat ≤ _
  omega

end Mobile.Compile
