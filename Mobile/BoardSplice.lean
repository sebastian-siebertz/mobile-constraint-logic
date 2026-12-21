module
public import Mobile.BoardReturn

@[expose] public section
/-! # Exact reachability under simultaneous subdivision of all weighted edges -/
namespace Mobile.Stretch
open Subdivision
variable {V E : Type} {G : Board V E}
variable {h : E → Bool} {g g' : F G → Bool} {f : F G}
variable {s : State V E} {r t : Nat}

theorem new_line (same : Board.AgreesOff f g g') (flip : g f ≠ g' f)
    (head : g = line G h f.val.1 (endPos G f (g f))) :
    g' = line G h f.val.1 (endPos G f (g' f)) := by
  funext k
  by_cases eq : k = f
  · subst k
    exact (line_flip h f _).symm
  rw [←same k eq,congrFun head k]
  have change := changes h f k eq
  cases a : g f <;> cases b : g' f <;> simp [a,b,endPos] at flip ⊢
  · exact change
  · exact change.symm

theorem extend (hist : History G s f.val.1 h t (endPos G f (g f)) r)
    {u : Nat} (flip : g f ≠ g' f) (pay : (stretch G).cost f (g f) ≤ r)
    (budget : u + (stretch G).cost f (g f) = r + (stretch G).cost f (g' f)) :
    History G s f.val.1 h t (endPos G f (g' f)) u := by
  refine ⟨hist.prior,hist.start,hist.travel.append ?_⟩
  have x := cost_cast f false
  have y := cost_cast f true
  change ((stretch G).cost f false:Int) = leftCost (dip G f.val.1) f.val.2 at x
  change ((stretch G).cost f true:Int) = rightCost (dip G f.val.1) f.val.2 at y
  cases a : g f <;> cases b : g' f <;> simp [a,b,endPos] at pay budget flip ⊢
  · exact .inl (canonical_step f.property.1 f.property.2 (by omega) (by omega))
  · exact .inr (canonical_step f.property.1 f.property.2 (by omega) (by omega))

theorem stage_step (ok : Proper G) {x y : State (W G) (F G)} (stage : Stage G s x)
    (step : (stretch G).Step x y) : Stage G s y := by
  cases step with
  | @plain g x y r a =>
    obtain ⟨u,v,rfl,rfl,adj⟩ := a.2.2
    obtain ⟨h,w,eq⟩ := at_core stage
    subst g
    have old : G.Ordinary h u v := ⟨(lift_avail ok).mp a.1,(lift_avail ok).mp a.2.1,adj⟩
    exact .core (w.tail (.plain old))
  | @turn g g' r t f same diff source dest pay budget =>
    obtain ⟨h,q,hist,head⟩ := enter (f:=f) ok stage source
    have tailHead := new_line same diff head
    have nxt := extend hist diff pay budget
    have tgt := bounds f (g' f)
    have avail : (stretch G).Available (line G h f.val.1 (endPos G f (g' f)))
        (place G f.val.1 (endPos G f (g' f))) := by
      rw [←tailHead]
      exact dest
    have completed := finish ok nxt tgt.1 tgt.2 avail
    unfold here at completed
    rw [←tailHead] at completed
    exact completed

theorem project (ok : Proper G) {x : State (W G) (F G)}
    (path : (stretch G).Walk (encode G s) x) : Stage G s x := by
  induction path with
  | refl => exact .core .refl
  | tail _ step ih => exact stage_step ok ih step

/-- All other-edge interactions at original vertices, as well as arbitrary
partial reversals inside replacement paths, are included in both walks. -/
theorem walk_iff (G : Board V E) (ok : Proper G) (s t : State V E) :
    (stretch G).Walk (encode G s) (encode G t) ↔ G.Walk s t := by
  refine ⟨fun path => ?_,lift_walk ok⟩
  cases t with
  | mk h v q =>
    obtain ⟨k,w,eq⟩ := at_core (project ok path)
    have heads : h = k := by
      funext e
      exact congrFun eq (⟨(e,0),Int.le_refl _,ok.pos e⟩ : F G)
    subst k
    exact w

end Mobile.Stretch
