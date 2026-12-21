module
public import Mobile.BoardLift

@[expose] public section
/-! # Projecting partial traversals between successive visits to original vertices -/
namespace Mobile.Stretch
open Subdivision
variable {V E : Type} {G : Board V E}
variable {e : E} {i j : Int} {h k : E → Bool} {v : V}

/-- Remember the last original vertex until the walk next returns to one.
The arrows on each other edge continue to point to a single end. -/
structure History (G : Board V E) (s : State V E) (e : E)
    (h : E → Bool) (q : Nat) (i : Int) (r : Nat) : Prop where
  prior : G.Walk s ⟨h,G.port e (h e),q⟩
  start : G.Available h (G.port e (h e))
  travel : Travel (size G e) (dip G e) (directed (atPort G e (h e)) q) (directed i r)

inductive Stage (G : Board V E) (s : State V E) : State (W G) (F G) → Prop where
  | core {t : State V E} : G.Walk s t → Stage G s (encode G t)
  | middle {e : E} {h : E → Bool} {q : Nat} {i : Int} {r : Nat} :
      0 < i ∧ i < size G e → History G s e h q i r → Stage G s (here G h e i r)

variable {s : State V E} {g g' : F G → Bool} {f : F G} {q r t : Nat}

theorem at_core (stage : Stage G s ⟨g,.inl v,r⟩) :
    ∃ h, G.Walk s ⟨h,v,r⟩ ∧ g = liftHead G h := by
  generalize eq : (⟨g,.inl v,r⟩ : State (W G) (F G)) = z at stage
  cases stage with
  | @core u prior =>
    cases u
    simp [encode] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact ⟨_,prior,rfl⟩
  | middle mid hist => simp [here,place,mid] at eq

theorem enter (ok : Proper G)
    (stage : Stage G s ⟨g,place G f.val.1 (endPos G f (g f)),r⟩)
    (avail : (stretch G).Available g (place G f.val.1 (endPos G f (g f)))) :
    ∃ h q, History G s f.val.1 h q (endPos G f (g f)) r ∧
      g = line G h f.val.1 (endPos G f (g f)) := by
  generalize loc : place G f.val.1 (endPos G f (g f)) = v at stage avail
  cases v with
  | inl v =>
    obtain ⟨pos,eq⟩ := trace_port ok loc
    obtain ⟨h,prior,head⟩ := at_core stage
    subst g
    rw [pos]
    have orig := (lift_avail ok).mp avail
    subst v
    exact ⟨h,r,⟨prior,orig,.refl⟩,(line_end ok (fun _ _ => rfl)).symm⟩
  | inr v =>
    generalize eq : (⟨g,.inr v,r⟩ : State (W G) (F G)) = z at stage
    cases stage with
    | core prior => simp [encode] at eq
    | @middle e h q i t mid hist =>
      simp only [here,State.mk.injEq] at eq
      obtain ⟨head,coord,rfl⟩ := eq
      have p := trace_mid mid (loc.trans coord)
      rw [p.2,p.1]
      exact ⟨h,q,hist,head⟩

theorem finish (ok : Proper G) (hist : History G s e h q i r)
    (lo : 0 ≤ i) (hi : i ≤ size G e)
    (avail : (stretch G).Available (line G h e i) (place G e i)) :
    Stage G s (here G h e i r) := by
  classical
  by_cases mid : 0 < i ∧ i < size G e
  · exact .middle mid hist
  let k := Function.update h e (decide (i = size G e))
  have same : Board.AgreesOff e h k := by
    intro f ne; simp [k,ne]
  have atEnd : atPort G e (k e) = i := by
    simp [atPort,k]
    split <;> omega
  rw [← atEnd,here_end ok same]
  apply Stage.core
  have reached : G.Available k (G.port e (k e)) := by
    rw [← atEnd,line_end ok same,place_end ok,lift_avail ok] at avail
    exact avail
  have walk := hist.travel
  rw [← atEnd] at walk
  by_cases eq : h e = k e
  · have eq' : h = k := by
      funext f
      by_cases ne : f = e
      · rwa [ne]
      exact same f ne
    have cash := congrArg Point.cash (excursion walk (congrArg (atPort G e) eq))
    change (q : Int) = r at cash
    have cash : q = r := by omega
    rw [←eq',←cash]
    exact hist.prior
  · have p := (local_iff ok e eq q r).mp walk
    exact hist.prior.tail (.turn e same eq hist.start reached p.1 p.2)

end Mobile.Stretch
