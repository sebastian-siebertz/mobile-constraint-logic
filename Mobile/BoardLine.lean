module
public import Mobile.BoardExpand

@[expose] public section
/-! # Availability on an expanded weighted edge and at shared ports -/
noncomputable section
namespace Mobile.Stretch
open Subdivision
variable {V E : Type} (G : Board V E)

def atPort (e : E) (b : Bool) : Int := if b then size G e else 0

def line (h : E → Bool) (e : E) (i : Int) (f : F G) : Bool := by
  classical
  exact if f.val.1 = e then decide (f.val.2 < i) else h f.val.1

def here (h : E → Bool) (e : E) (i : Int) (q : Nat) :
    State (W G) (F G) := ⟨line G h e i, place G e i,q⟩

variable {G} {e : E} {i j : Int} {h k : E → Bool} {v : V}

theorem dip_bounds (G : Board V E) (e : E) : 0 ≤ dip G e ∧ dip G e ≤ size G e := by
  have := G.positive e false
  have := G.positive e true
  unfold dip size
  omega

theorem bounds (f : F G) (b : Bool) : 0 ≤ endPos G f b ∧ endPos G f b ≤ size G f.val.1 := by
  have := f.property
  unfold endPos
  split <;> omega

theorem in_range (ok : Proper G) (e : E) (b : Bool) :
    0 ≤ atPort G e b ∧ atPort G e b ≤ size G e := by
  have := ok.pos e
  cases b <;> simp [atPort] <;> omega

theorem place_end (ok : Proper G) (e : E) (b : Bool) :
    place G e (atPort G e b) = .inl (G.port e b) := by
  have := ok.pos e
  cases b <;> simp [atPort,place,show (0:Int) ≠ size G e by omega]

theorem trace_port (ok : Proper G) {f : F G} {b : Bool}
    (loc : place G f.val.1 (endPos G f b) = .inl v) :
    endPos G f b = atPort G f.val.1 b ∧ G.port f.val.1 b = v := by
  have eq : endPos G f b = atPort G f.val.1 b := by
    have := f.property
    unfold place at loc
    split at loc
    · contradiction
    cases b <;> simp [atPort,endPos] at * <;> omega
  rw [eq,place_end ok] at loc
  exact ⟨eq, Sum.inl.inj loc⟩

theorem trace_mid {f : F G} {b : Bool} (mid : 0 < i ∧ i < size G e)
    (loc : place G f.val.1 (endPos G f b) = place G e i) :
    f.val.1 = e ∧ endPos G f b = i := by
  unfold place at loc
  rw [dite_eq_left mid] at loc
  split at loc
  · exact Prod.mk.inj (congrArg Subtype.val (Sum.inr.inj loc))
  · contradiction

theorem lift_avail (ok : Proper G) :
    (stretch G).Available (liftHead G h) (.inl v) ↔ G.Available h v := by
  constructor
  · intro avail e b which
    let j := if b then size G e - 1 else 0
    have := ok.pos e
    let f : F G := ⟨(e,j),by simp only [j]; split <;> omega⟩
    have eq : endPos G f b = atPort G e b := by simp [endPos,atPort,f,j]; split <;> omega
    apply avail f b
    change place G e (endPos G f b) = .inl v
    rw [eq,place_end ok,which]
  · intro avail f b loc
    exact avail _ _ (trace_port ok loc).2

theorem line_end (ok : Proper G) (same : Board.AgreesOff e h k) :
    line G h e (atPort G e (k e)) = liftHead G k := by
  funext f
  have := f.property
  have lim := ok.pos e
  unfold line liftHead at *
  split
  · rename_i eq
    rw [eq] at this ⊢
    cases b : k e <;> simp [atPort] <;> omega
  · exact same _ (by assumption)

theorem here_end (ok : Proper G) (same : Board.AgreesOff e h k) (q : Nat) :
    here G h e (atPort G e (k e)) q = encode G ⟨k,G.port e (k e),q⟩ := by
  simp [here,line_end ok same,place_end ok,encode]

theorem line_mid (mid : 0 < i ∧ i < size G e) :
    (stretch G).Available (line G h e i) (place G e i) := by
  intro f b loc
  obtain ⟨a,u⟩ := trace_mid mid loc
  cases b <;> simp [endPos,line,a] at u ⊢ <;> omega

theorem changes (h : E → Bool) (f : F G) :
    Board.AgreesOff f (line G h f.val.1 f.val.2) (line G h f.val.1 (f.val.2+1)) := by
  intro g ne
  simp only [line]
  split
  · have diff : g.val.2 ≠ f.val.2 := by
      intro eq; apply ne; exact Subtype.ext (Prod.ext (by assumption) eq)
    simp only [decide_eq_decide]
    omega
  · rfl

theorem line_flip (h : E → Bool) (f : F G) (b : Bool) :
    line G h f.val.1 (endPos G f b) f = b := by
  cases b <;> simp [line,endPos]

end Mobile.Stretch
