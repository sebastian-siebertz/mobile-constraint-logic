module
public import Mobile.BoardLine

@[expose] public section
/-! # Lifting traversals of a single edge into the whole expanded board -/
namespace Mobile.Stretch
open Subdivision
variable {V E : Type} {G : Board V E}
variable {e : E} {i j : Int} {h k : E → Bool} {v : V}

/-- Includes the availability of the other edges at both endpoints. -/
def Clear (G : Board V E) (h : E → Bool) (e : E) :=
  ∀ i, 0 ≤ i → i ≤ size G e → (stretch G).Available (line G h e i) (place G e i)

theorem clear_edge (ok : Proper G) (same : Board.AgreesOff e h k) (flip : h e ≠ k e)
    (a : G.Available h (G.port e (h e))) (b : G.Available k (G.port e (k e))) :
    Clear G h e := by
  intro i lo hi
  by_cases mid : 0 < i ∧ i < size G e
  · exact line_mid mid
  have eq : i = atPort G e (h e) ∨ i = atPort G e (k e) := by
    cases x : h e <;> cases y : k e <;> simp [atPort,x,y] at * <;> omega
  rcases eq with rfl|rfl
  · rw [line_end ok (show Board.AgreesOff e h h from fun _ _ => rfl),place_end ok,lift_avail ok]
    exact a
  · rw [line_end ok same,place_end ok,lift_avail ok]
    exact b

theorem cost_cast (f : F G) (b : Bool) :
    ((stretch G).cost f b : Int) = localCost G f.val.1 f.val.2 b := by
  change ((localCost G f.val.1 f.val.2 b).toNat:Int) = _
  apply Int.toNat_of_nonneg
  cases b <;> simp [localCost,leftCost,rightCost] <;> split <;> omega

theorem lift_forward (clear : Clear G h e) {s t : Point}
    (f : Forward (size G e) (dip G e) s t) :
    (stretch G).Step (here G h e s.pos s.cash.toNat) (here G h e t.pos t.cash.toNat) := by
  let g : F G := ⟨(e,s.pos),f.nonneg,f.bound⟩
  let l := line G h e s.pos
  let r := line G h e t.pos
  have xh : l g = false := by simp [l,line,g]
  have yh : r g = true := by simp [r,line,g,f.next]
  have xp : (stretch G).port g (l g) = place G e s.pos := by simp [stretch,g,xh,endPos]
  have yp : (stretch G).port g (r g) = place G e t.pos := by simp [stretch,g,yh,endPos,f.next]
  have k := cost_cast g false
  have m := cost_cast g true
  change ((stretch G).cost g false:Int) = leftCost (dip G e) s.pos at k
  change ((stretch G).cost g true:Int) = rightCost (dip G e) s.pos at m
  have pay := f.paid
  have net := f.budget
  have step : (stretch G).Step
      ⟨l,(stretch G).port g (l g),s.cash.toNat⟩
      ⟨r,(stretch G).port g (r g),t.cash.toNat⟩ := by
    apply Board.Step.turn g _ (by rw [xh,yh]; decide)
    · rw [xp]
      exact clear s.pos f.nonneg (Int.le_of_lt f.bound)
    · rw [yp]
      have := f.next
      have := f.nonneg
      have := f.bound
      exact clear t.pos (by omega) (by omega)
    · rw [xh]; omega
    · rw [xh,yh]; omega
    · unfold l r
      rw [f.next]
      exact changes h g
  rw [xp,yp] at step
  exact step

theorem lift_path (clear : Clear G h e) {s t : Point}
    (p : Travel (size G e) (dip G e) s t) :
    (stretch G).Walk (here G h e s.pos s.cash.toNat) (here G h e t.pos t.cash.toNat) := by
  induction p with
  | refl => exact .refl
  | append _ step ih =>
    apply ih.tail
    exact step.elim (lift_forward clear)
      (fun f => (stretch G).reversible (lift_forward clear f))

theorem local_iff (ok : Proper G) (e : E) {a b : Bool} (flip : a ≠ b) (q r : Nat) :
    Travel (size G e) (dip G e)
      (directed (atPort G e a) q) (directed (atPort G e b) r) ↔
      G.cost e a ≤ q ∧ r + G.cost e a = q + G.cost e b := by
  have bounds := dip_bounds G e
  cases a <;> cases b <;> try contradiction
  · rw [show atPort G e false = 0 from rfl,show atPort G e true = size G e from rfl,
      endpoints (ok.pos e) bounds.1 bounds.2]
    unfold dip size
    omega
  · have eq := endpoints (q := (r:Int)) (r := (q:Int)) (ok.pos e) bounds.1 bounds.2
    have swap : G.cost e true ≤ q ∧ r + G.cost e true = q + G.cost e false ↔
        (dip G e+1 ≤ r ∧ (q:Int) = r-dip G e+(size G e-dip G e)) := by
      unfold dip size; omega
    exact ⟨fun p => swap.mpr (eq.mp p.rev), fun m => (eq.mpr (swap.mp m)).rev⟩

theorem lift_step (ok : Proper G) {s t} (step : G.Step s t) :
    (stretch G).Walk (encode G s) (encode G t) := by
  cases step with
  | @plain h x y q a =>
    exact .single (.plain ⟨(lift_avail ok).mpr a.1,(lift_avail ok).mpr a.2.1, x,y,rfl,rfl,a.2.2⟩)
  | @turn h k q r e same diff a b pay budget =>
    have lifted := lift_path (clear_edge ok same diff a b)
      ((local_iff ok e diff q r).mpr ⟨pay,budget⟩)
    simp only [directed,Int.toNat_natCast] at lifted
    rwa [here_end ok (show Board.AgreesOff e h h from fun _ _ => rfl),here_end ok same] at lifted

theorem lift_walk (ok : Proper G) {s t} (path : G.Walk s t) :
    (stretch G).Walk (encode G s) (encode G t) := by
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact ih.trans (lift_step ok step)

end Mobile.Stretch
