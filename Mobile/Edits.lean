module
public import Mobile.Zigzag

/-! # Equivalence of one-bit edits and whole-row edits

A whole-row edit may change any subset of the editable channels on that
row. No outside coordinates or forced slots can change. -/
@[expose] public section
namespace Mobile.Zigzag
variable (S : Scan)

def CanEdit (h j : Int) :=
  Channel S j ∧ j % 2 = h % 2 ∧ S.mutableBit j

inductive Rewrite : Page → Page → Prop
  | rewrite {h x y} : End S h → (∀ j, x j ≠ y j → CanEdit S h j) →
      Rewrite (h,x) (h,y)
  | cross {x} : Pass S x → Rewrite (0,x) (S.last,x)

theorem one_edit {p q} (r : Row S p q) : Rewrite S p q := by
  cases r with
  | cross h => exact .cross h
  | @edit h j x y e ch parity b keep =>
    refine .rewrite e (fun i ne => ?_)
    by_cases eq : i = j
    · exact eq.symm ▸ (show CanEdit S h j from ⟨ch,parity,b⟩)
    exact (ne (keep i eq)).elim

theorem edit_many {h : Int} {x y : Bits} (e : End S h)
    (allowed : ∀ j, x j ≠ y j → CanEdit S h j) :
    Walk (Row S) (h,x) (h,y) := by
  suffices ∀ (n : Nat) (z : Bits), (∀ j, x j ≠ z j → CanEdit S h j) →
      (∀ j, x j ≠ z j → j ≤ n) → Walk (Row S) (h,x) (h,z) by
    exact this S.last.toNat y allowed fun j ne => by have := (allowed j ne).1; unfold Channel at this; omega
  intro n
  induction n with
  | zero =>
    intro z permit bound
    have same : x = z := by
      funext j
      apply Classical.byContradiction; intro ne
      have := (permit j ne).1
      have := bound j ne
      unfold Channel at *; omega
    subst z; exact .refl
  | succ n ih =>
    intro z permit bound
    let j : Int := n+1
    by_cases eq : x j = z j
    · apply ih z permit
      intro i ne
      have : i ≠ j := by intro e; exact ne (e.symm ▸ eq)
      have := bound i ne
      unfold j at *; omega
    let mid : Bits := fun i => if i = j then x i else z i
    have prior : Walk (Row S) (h,x) (h,mid) := by
      apply ih
      · intro i ne
        by_cases f : i = j
        · simp [mid,f] at ne
        · exact permit i (by simpa [mid,f] using ne)
      · intro i ne
        by_cases f : i = j
        · simp [mid,f] at ne
        · have := bound i (by simpa [mid,f] using ne)
          unfold j at *; omega
    obtain ⟨ch,par,b⟩ := permit j eq
    exact .next prior (.inl (.edit e ch par b (fun i ne => by simp [mid,ne])))

theorem rewrite_walk {p q} :
    Walk (Rewrite S) p q ↔ Walk (Row S) p q := by
  have liftStep {u v} (h : Rewrite S u v) : Walk (Row S) u v := by
    cases h with
    | cross a => exact .one (.cross a)
    | rewrite e m => exact edit_many S e m
  constructor
  · intro w
    induction w with
    | refl => exact .refl
    | next _ step ih =>
      exact ih.trans (step.elim liftStep (fun h => (liftStep h).rev))
  · intro w
    induction w with
    | refl => exact .refl
    | next _ step ih => exact .next ih (step.imp (one_edit S) (one_edit S))

theorem whole_row_scan {p q} (a : End S p.1) (b : End S q.1) (v : Valid S p.2) :
    Walk (Arc S) (endpoint p) (endpoint q) ↔ Walk (Rewrite S) p q :=
  (zigzag_scan S a b v).trans (rewrite_walk S).symm

end Mobile.Zigzag
