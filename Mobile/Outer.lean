module
public import Mobile.Interlock
public import Mathlib.Data.Fintype.Card

@[expose] public section
/-!
# Outerplane certificate for the three-bank interlock

`order` is a bijection from the actual interlock vertices to consecutive
positions in cyclic order. `noncrossing` excludes every pair of alternating
edge endpoints. Hence these positions certify an outerplane drawing in
the combinatorial (cyclic-order) convention.
-/

namespace Mobile.Interlock

open Bank V

/-- Bank sites beyond the end of their path, and exterior vertices, are omitted. -/
def Inside (a b : ℕ) : V → Prop
  | outside _ => False
  | site r i => i < 6 * len a b r
  | _ => True

def size (a b : ℕ) := 12*a + 6*b + 5

/-- The order x, reversed X, h, reversed B, v, u, Y, y. -/
def pos (a b : ℕ) : V → ℕ
  | x => 0
  | site X i => 6*b - i
  | h => 6*b + 1
  | site B i => 6*b + 6*a + 1 - i
  | v => 6*b + 6*a + 2
  | u => 6*b + 6*a + 3
  | site Y i => 6*b + 6*a + 4 + i
  | y => 6*b + 12*a + 4
  | outside _ => 0

variable {a b : ℕ} {p q r s : V}

theorem pos_bound (hp : Inside a b p) : pos a b p < size a b := by
  cases p <;> try (rename_i l _; cases l)
  all_goals simp [Inside,len,pos,size] at *
  all_goals omega

theorem pos_unique (hp : Inside a b p) (hq : Inside a b q) (e : pos a b p = pos a b q) :
    p = q := by
  cases p <;> try (rename_i l _; cases l)
  all_goals cases q <;> try (rename_i l _; cases l)
  all_goals simp [Inside,len,pos] at *
  all_goals omega

theorem pos_surj (i : ℕ) (hi : i < size a b) : ∃ p, Inside a b p ∧ pos a b p = i := by
  unfold size at hi
  by_cases hx : i = 0
  · exact ⟨x, trivial, hx.symm⟩
  by_cases hX : i ≤ 6*b
  · exact ⟨site X (6*b-i), by simp [Inside,len]; omega, by simp [pos]; omega⟩
  by_cases hh : i = 6*b+1
  · exact ⟨h, trivial, hh.symm⟩
  by_cases hB : i ≤ 6*b+6*a+1
  · exact ⟨site B (6*b+6*a+1-i), by simp [Inside,len]; omega, by simp [pos]; omega⟩
  by_cases hv : i = 6*b+6*a+2
  · exact ⟨v, trivial, hv.symm⟩
  by_cases hu : i = 6*b+6*a+3
  · exact ⟨u, trivial, hu.symm⟩
  by_cases hY : i ≤ 6*b+12*a+3
  · exact ⟨site Y (i-(6*b+6*a+4)), by simp [Inside,len]; omega, by simp [pos]; omega⟩
  exact ⟨y, trivial, by simp [pos]; omega⟩

noncomputable def order (a b : ℕ) : {p // Inside a b p} ≃ Fin (size a b) :=
  Equiv.ofBijective (fun p => ⟨pos a b p.val, pos_bound p.property⟩)
    ⟨fun p q e => Subtype.ext (pos_unique p.property q.property (congrArg Fin.val e)),
      fun i => by
        obtain ⟨p,hp,e⟩ := pos_surj i i.isLt
        exact ⟨⟨p,hp⟩, Fin.ext e⟩⟩


noncomputable instance (a b : ℕ) : Fintype {p // Inside a b p} :=
  Fintype.ofEquiv _ (order a b).symm

theorem vertex_count (a b : ℕ) :
    Fintype.card {p // Inside a b p} = 12*a + 6*b + 5 := by
  rw [Fintype.card_congr (order a b),Fintype.card_fin]
  rfl

/-- All the edges either follow the boundary or belong to one of three
fans, with the two special chords from x to u and y. -/
def Arc (a b i j : ℕ) : Prop :=
  i < j ∧ j ≤ pos a b y ∧
  (j = i+1 ∨
    (i = 0 ∧ (j ≤ pos a b h ∨ j = pos a b u ∨ j = pos a b y)) ∨
    (i = pos a b h ∧ j ≤ pos a b u) ∨ (pos a b u ≤ i ∧ j = pos a b y))

theorem arcs (hp : Inside a b p) (hq : Inside a b q) (e : Edge p q) :
    Arc a b (pos a b p) (pos a b q) ∨ Arc a b (pos a b q) (pos a b p) := by
  cases e
  case line l i => cases l <;> simp [Arc,Inside,len,pos] at * <;> omega
  case fan l i m => cases l <;> simp [Arc,Inside,len,pos,ctrl] at * <;> omega
  all_goals simp [Arc,Inside,pos] at *
  all_goals omega

theorem forward_arc (hp : Inside a b p) (hq : Inside a b q) (e : Edge p q ∨ Edge q p)
    (lt : pos a b p < pos a b q) : Arc a b (pos a b p) (pos a b q) := by
  have hh : Arc a b (pos a b p) (pos a b q) ∨ Arc a b (pos a b q) (pos a b p) :=
    e.elim (arcs hp hq) (fun f => (arcs hq hp f).symm)
  exact hh.resolve_right (fun hr => (Nat.not_lt_of_ge (Nat.le_of_lt lt)) hr.1)

/-- Edges cannot alternate in cyclic order. Each edge can be given
either orientation, and the two edges can be exchanged. -/
theorem noncrossing (hp : Inside a b p) (hq : Inside a b q)
    (hr : Inside a b r) (hs : Inside a b s)
    (e : Edge p q ∨ Edge q p) (f : Edge r s ∨ Edge s r) :
    ¬ (pos a b p < pos a b r ∧ pos a b r < pos a b q ∧ pos a b q < pos a b s) := by
  rintro ⟨l,m,n⟩
  have he := forward_arc hp hq e (Nat.lt_trans l m)
  have hf := forward_arc hr hs f (Nat.lt_trans m n)
  unfold Arc at he hf
  have : pos a b h < pos a b u := by simp [pos]; omega
  omega

theorem port_edge (a b : ℕ) :
    Edge x y ∧ pos a b x = 0 ∧ pos a b y + 1 = size a b := by
  exact ⟨.xy,rfl,by simp [pos,size]; omega⟩

end Mobile.Interlock
