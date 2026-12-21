module
public import Mobile.BoardLinks

@[expose] public section
/-! # Exact guards on the five types of weighted edges -/
namespace Mobile.Physical
open Score Zigzag
variable {P : Program} {D : Int} {pad : Bits} {z y : Z}
variable {h i j : Int} {w : Tape} {u v : Pos}

/-- True in the direction of increasing signed depth. The external
sum is unchanged, so either direction is affordable under this guard. -/
structure Climb (P : Program) (D : Int) (z y : Z) : Prop where
  marker : z.h = y.h
  current : z.i = y.i
  tape : z.w = y.w
  up : depth y.v = depth z.v + 1
  paid : offset P D (vertex z) ≤ outside P D z.h z.i z.w

def Both (P : Program) (D : Int) (z y : Z) :=
  Climb P D z y ∨ Climb P D y z

theorem weight_wf (edge : Weight P.scan h i w u v) :
    WF P pad ⟨h,i,u,w⟩ ↔ WF P pad ⟨h,i,v,w⟩ := by
  have eq : Allowed P (i,depth u) ↔ Allowed P (i,depth v) := by
    cases edge <;> simp [Allowed,depth,Channel] at * <;> omega
  constructor
  · intro H; exact ⟨eq.mp H.current,H.marker,H.parity,H.fixed,H.pending⟩
  · intro H; exact ⟨eq.mpr H.current,H.marker,H.parity,H.fixed,H.pending⟩

theorem neighbor_wf (neigh : Neighbor P.scan z y) (wf : WF P pad z) : WF P pad y := by
  have arc_wf {p q} (r : Arc P.scan p q) : WF P pad p ↔ WF P pad q := by
    cases r with
    | paid _ _ edge => exact weight_wf edge
    | zig adj => exact (Swap.zig (P := P) adj).wf
    | @link h j s w ch par old =>
      exact (Swap.across (t := w) ch par old old (.inr rfl) (fun _ _ => rfl)).wf
    | @write h j s w ch _ par old =>
      exact (Swap.across ch par old (erase_same w j) (.inl rfl)
        (by intro k ne; simp [erase,ne])).wf
  exact neigh.elim (fun f => (arc_wf f).mp wf) (fun f => (arc_wf f).mpr wf)

theorem weight_allowed (large : Large P D) (off : P.other = other P D)
    (wf : WF P pad ⟨h,i,u,w⟩)
    (g : good P.scan ⟨h,i,u,w⟩) (alone : Alone w)
    (edge : Weight P.scan h i w u v) :
    Both P D ⟨h,i,u,w⟩ ⟨h,i,v,w⟩ := by
  have valid := wf.current
  have valid' := ((weight_wf edge).mp wf).current
  have valid_pair : Allowed P (i,depth u) := valid
  have valid_pair' : Allowed P (i,depth v) := valid'
  have pay (k : Int) (step : EdgeAt P (i,k))
      (ready : (k = 0 ∨ k = 2) → enter P.scan h (i+1) (decide (k = 2)) w) :
      offset P D (i,k) ≤ outside P D h i w := by
    apply (affordable large wf ⟨_,step⟩ rfl).mpr
    refine ⟨g,alone,fun test => ?_⟩
    have ch : Channel P.scan (i+1) := by
      simp only [Allowed,EdgeAt] at step
      change k = 0 ∨ k = 2 at test
      unfold Channel; omega
    exact (entrance large off wf ch g _).mp (ready test)
  cases edge with
  | r0 _ f => exact .inl ⟨rfl,rfl,rfl,rfl,pay 0 ⟨valid_pair,valid_pair'⟩ (fun _ => f)⟩
  | p _ => exact .inl ⟨rfl,rfl,rfl,rfl,pay 1 ⟨valid_pair,valid_pair'⟩ (by omega)⟩
  | r1 _ f => exact .inl ⟨rfl,rfl,rfl,rfl,pay 2 ⟨valid_pair,valid_pair'⟩ (fun _ => f)⟩
  | l0 _ => exact .inr ⟨rfl,rfl,rfl,rfl,pay (-1) ⟨valid_pair',valid_pair⟩ (by omega)⟩
  | l1 _ => exact .inr ⟨rfl,rfl,rfl,rfl,pay (-2) ⟨valid_pair',valid_pair⟩ (by omega)⟩

theorem classify (large : Large P D) (off : P.other = other P D)
    (wf : WF P pad z) (neigh : Neighbor P.scan z y) :
    (Swap P z y ∨ Swap P y z) ∨ Both P D z y := by
  have forward {a b} (ok : WF P pad a) (arc : Arc P.scan a b) :
      Swap P a b ∨ Both P D a b := by
    cases arc with
    | zig adj => exact .inl (.zig adj)
    | paid g one edge => exact .inr (weight_allowed large off ok g one edge)
    | link ch par old => exact .inl (.across ch par old old (.inr rfl) (fun _ _ => rfl))
    | @write h j s w ch _ par old =>
      exact .inl (.across ch par old (erase_same w j) (.inl rfl)
        (by intro k ne; simp [erase,ne]))
  have wf' := neighbor_wf neigh wf
  rcases neigh with a|a
  · exact (forward wf a).imp Or.inl id
  · exact (forward wf' a).imp Or.inr Or.symm

theorem depth_surj {d : Int} (a : -2 ≤ d) (b : d ≤ 3) : ∃ v, depth v = d := by
  have : d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨.L true,rfl⟩
  · exact ⟨.L false,rfl⟩
  · exact ⟨.centre,rfl⟩
  · exact ⟨.R false,rfl⟩
  · exact ⟨.P,rfl⟩
  · exact ⟨.R true,rfl⟩

theorem climb_arc (large : Large P D) (bits : ∀ j, P.mutableBit j)
    (off : P.other = other P D) (wf : WF P pad z)
    (vy : Allowed P (vertex y)) (cl : Climb P D z y) :
    Neighbor P.scan z y := by
  obtain ⟨h,i,u,w⟩ := z
  obtain ⟨h',i',v,w'⟩ := y
  obtain ⟨a,b,c,up,pay⟩ := cl
  simp only [vertex] at a b c up pay vy
  subst h' i' w'
  have step : EdgeAt P (i,depth u) := ⟨wf.current,by simpa only [← up] using vy⟩
  obtain ⟨g,al,test⟩ := (affordable large wf ⟨_,step⟩ rfl).mp pay
  have permit (guard : depth u = 0 ∨ depth u = 2) :
      enter P.scan h (i+1) (decide (depth u = 2)) w := by
    have ch : Channel P.scan (i+1) := by
      simp only [Allowed,EdgeAt] at step
      unfold Channel; omega
    exact (entrance large off wf ch g _).mpr (test guard)
  simp only [Allowed, EdgeAt] at step
  cases u <;> try rename_i s; cases s
  all_goals cases v <;> try rename_i s; cases s
  all_goals simp only [depth] at up permit step
  all_goals try omega
  case centre.R.false =>
    exact .inl (.paid g al (.r0 (by unfold Channel; omega) (permit (by simp))))
  case R.false.P => exact .inl (.paid g al (.p (bits _)))
  case P.R.true => exact .inl (.paid g al (.r1 (bits _) (permit (by simp))))
  case L.false.centre => exact .inr (.paid g al (.l0 (by unfold Channel; omega)))
  case L.true.L.false => exact .inr (.paid g al (.l1 (bits _)))

theorem transfer_wf (wf : WF P pad z) (vy : Allowed P (vertex y))
    (eq : Both P D z y) : WF P pad y := by
  have h : y.h = z.h ∧ y.i = z.i ∧ y.w = z.w := by
    rcases eq with e|e
    · exact ⟨e.marker.symm,e.current.symm,e.tape.symm⟩
    · exact ⟨e.marker,e.current,e.tape⟩
  obtain ⟨a,b,c⟩ := h
  exact ⟨vy,by rw [a]; exact wf.marker,by rw [a,b]; exact wf.parity,
    by rw [c]; exact wf.fixed,by rw [a,b,c]; exact wf.pending⟩

theorem both_arc (large : Large P D) (bits : ∀ j, P.mutableBit j)
    (off : P.other = other P D) (wf : WF P pad z)
    (vy : Allowed P (vertex y)) (cl : Both P D z y) :
    Neighbor P.scan z y := by
  have wf' := transfer_wf wf vy cl
  rcases cl with f|f
  · exact climb_arc large bits off wf vy f
  · exact (climb_arc large bits off wf' wf.current f).symm

end Mobile.Physical
