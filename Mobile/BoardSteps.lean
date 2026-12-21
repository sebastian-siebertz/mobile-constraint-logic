module
public import Mobile.BoardWeight

@[expose] public section
/-! # Edge-by-edge simulation between scan states and MCL -/
namespace Mobile.Physical
open Score Zigzag
variable {P : Program} {D : Int} {pad : Bits} {z y : Z}
abbrev Config (P : Program) := Mobile.State (V P) (E P)

structure Represents (P : Program) (D : Int) (pad : Bits) (z : Z) (s : Config P) : Prop where
  wf : WF P pad z
  pos : s.v.val = vertex z
  orient : s.h = arrows P z
  budget : (s.q:Int) = cash P D z

def physical (D : Int) {z : Z} (wf : WF P pad z) : Config P :=
  ⟨arrows P z,⟨vertex z,wf.current⟩,(cash P D z).toNat⟩

variable {s t : Config P}

theorem realizes (wf : WF P pad z) (pay : 0 ≤ cash P D z) :
    Represents P D pad z (physical D wf) :=
  ⟨wf,rfl,rfl,by simp [physical,pay]⟩

theorem Represents.available (r : Represents P D pad z s) (large : Large P D) :
    (board P D large).Available s.h s.v := by
  rw [r.orient,available_iff large r.wf,r.pos]
  exact sel_current z

theorem Represents.same (r : Represents P D pad z s) :
    physical D r.wf = s := by
  obtain ⟨h,v,q⟩ := s
  have he := r.orient
  have ve := r.pos
  have qe := r.budget
  simp only at he ve qe
  have eq : (⟨vertex z,r.wf.current⟩ : V P) = v := Subtype.ext ve.symm
  unfold physical
  rw [eq,←he,←qe]
  simp

theorem step_swap (large : Large P D) (r : Represents P D pad z s)
    (e : Swap P z y ∨ Swap P y z) :
    ∃ t, (board P D large).Step s t ∧ Represents P D pad y t := by
  have wf := e.elim (fun f => f.wf.mp r.wf) (fun f => f.wf.mpr r.wf)
  have orient : arrows P z = arrows P y := by
    have eq := e.elim (fun f => f.same) (fun f => f.same.symm)
    funext a
    unfold arrows
    rw [eq]
  have budget := e.elim (fun f => f.money D) (fun f => (f.money D).symm)
  let v : V P := ⟨vertex y,wf.current⟩
  have rep : Represents P D pad y ⟨s.h,v,s.q⟩ :=
    ⟨wf,rfl,r.orient.trans orient,r.budget.trans budget⟩
  refine ⟨_, .plain ⟨r.available large,rep.available large,?_⟩,rep⟩
  change Link s.v.val (vertex y) ∨ Link (vertex y) s.v.val
  rw [r.pos]
  exact e.elim Swap.link (fun f => f.link.symm)

theorem Climb.vals (cl : Climb P D z y) (large : Large P D)
    (wf : WF P pad z) (vy : Allowed P (vertex y)) :
    0 ≤ cash P D z ∧ 0 ≤ cash P D y := by
  have edge : EdgeAt P (vertex z) := by
    refine ⟨wf.current,?_⟩
    simp only [vertex,←cl.up,cl.current]
    exact vy
  have f := offset_bound large edge
  have a := value_bound large wf.current
  have b := value_bound large vy
  have := large.pos
  have pay := cl.paid
  unfold cash
  rw [←cl.marker,←cl.current,←cl.tape]
  omega

theorem Climb.step (cl : Climb P D z y) (large : Large P D)
    (r : Represents P D pad z s) (u : Represents P D pad y t) :
    (board P D large).Step s t := by
  have edge : EdgeAt P (vertex z) := by
    refine ⟨r.wf.current,?_⟩
    simp only [vertex,←cl.up,cl.current]
    exact u.wf.current
  let e : E P := ⟨vertex z,edge⟩
  have xh : s.h e = false := by
    rw [r.orient]
    simp [arrows,e,vertex,sel_current]
  have yh : t.h e = true := by
    rw [u.orient]
    simp [arrows,e,vertex,cl.current,sel_current,cl.up]
  have xp : port P e false = s.v := Subtype.ext r.pos.symm
  have yp : port P e true = t.v := by
    apply Subtype.ext
    rw [u.pos]
    simp [port,e,vertex,cl.current,cl.up]
  have x : (board P D large).port e (s.h e) = s.v := by rw [xh]; exact xp
  have y' : (board P D large).port e (t.h e) = t.v := by rw [yh]; exact yp
  have agree : Board.AgreesOff e s.h t.h := by
    intro f ne
    rw [r.orient,u.orient]
    unfold arrows
    by_cases same : f.val.1 = z.i
    · have diff : f.val.2 ≠ depth z.v := by
        intro eq
        exact ne (Subtype.ext (Prod.ext same eq))
      rw [same,sel_current,cl.current,sel_current,cl.up]
      simp only [decide_eq_decide]
      omega
    · simp [sel,same,←cl.current,←cl.marker,←cl.tape]
  have p := r.budget
  have q := u.budget
  have pay := cl.paid
  unfold cash at p q
  rw [←cl.marker,←cl.current,←cl.tape] at q
  have lo : price P D e false = 6*D + offset P D (vertex z) + value P D (vertex z) := rfl
  have hi : price P D e true = 6*D + offset P D (vertex z) + value P D (vertex y) := by
    unfold price; rw [yp,u.pos]
  have a := price_bound large e false
  have b := price_bound large e true
  have := large.pos
  have step : (board P D large).Step
      ⟨s.h,(board P D large).port e (s.h e),s.q⟩
      ⟨t.h,(board P D large).port e (t.h e),t.q⟩ := by
    apply Board.Step.turn e agree (by rw [xh,yh]; decide)
    · rw [x]; exact r.available large
    · rw [y']; exact u.available large
    · rw [xh]
      change (price P D e false).toNat ≤ s.q
      omega
    · rw [xh,yh]
      change t.q + (price P D e false).toNat = s.q + (price P D e true).toNat
      omega
  rw [x,y'] at step
  exact step

theorem forward (large : Large P D) (off : P.other = other P D)
    (r : Represents P D pad z s) (neigh : Neighbor P.scan z y) :
    ∃ t, (board P D large).Step s t ∧ Represents P D pad y t := by
  have wf := neighbor_wf neigh r.wf
  rcases classify large off r.wf neigh with e|e|e
  · exact step_swap large r e
  · have u := realizes wf (e.vals large r.wf wf.current).2
    exact ⟨_,e.step large r u,u⟩
  · have u := realizes wf (e.vals large wf r.wf.current).1
    exact ⟨_,(board P D large).reversible (e.step large u r),u⟩

end Mobile.Physical
