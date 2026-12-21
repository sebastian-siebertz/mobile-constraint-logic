module
public import Mobile.BoardSteps

@[expose] public section
/-! # Reconstructing a coordinate step from every MCL step -/
namespace Mobile.Physical
open Score Zigzag
variable {P : Program} {D : Int} {pad : Bits} {z y : Z} {s t : Config P}

theorem back_plain (large : Large P D) (bits : ∀ j, P.mutableBit j)
    (r : Represents P D pad z s) (v : V P)
    (step : (board P D large).Ordinary s.h s.v v) :
    ∃ y, Neighbor P.scan z y ∧ Represents P D pad y ⟨s.h,v,s.q⟩ := by
  have avail := step.2.1
  rw [r.orient,available_iff large r.wf] at avail
  obtain ⟨y,e,loc⟩ := swap_back r.wf r.pos.symm step.2.2 avail
  have neigh : Neighbor P.scan z y :=
    e.imp (fun a => a.arc bits) (fun a => a.arc bits)
  have orient : arrows P z = arrows P y := by
    have eq := e.elim (fun f => f.same) (fun f => f.same.symm)
    funext a
    unfold arrows
    rw [eq]
  have budget := e.elim (fun f => f.money D) (fun f => (f.money D).symm)
  exact ⟨y,neigh,neighbor_wf neigh r.wf,loc.symm,r.orient.trans orient,r.budget.trans budget⟩

theorem back_turn (large : Large P D) (bits : ∀ j, P.mutableBit j)
    (off : P.other = other P D) (r : Represents P D pad z s) (e : E P)
    (sx : (port P e (s.h e)) = s.v) (ty : (port P e (t.h e)) = t.v)
    (agree : Board.AgreesOff e s.h t.h) (diff : s.h e ≠ t.h e)
    (pay : (price P D e (s.h e)).toNat ≤ s.q)
    (budget : t.q + (price P D e (s.h e)).toNat = s.q + (price P D e (t.h e)).toNat) :
    ∃ y, Neighbor P.scan z y ∧ Represents P D pad y t := by
  have source : (port P e (s.h e)).val = vertex z := by rw [sx,r.pos]
  have iv : e.val.1 = z.i := by
    have eq := congrArg Prod.fst source
    cases h : s.h e <;> simp [h,port,vertex] at eq <;> assumption
  have target : t.v.val.1 = z.i := by
    rw [← ty]
    cases t.h e <;> exact iv
  obtain ⟨v,hv⟩ := depth_surj t.v.property.2.2.1 t.v.property.2.2.2.1
  let y : Z := ⟨z.h,z.i,v,z.w⟩
  have loc : t.v.val = vertex y := Prod.ext target hv.symm
  have legal : Allowed P (vertex y) := loc ▸ t.v.property
  have src : price P D e (s.h e) = 6*D + offset P D e.val + value P D (vertex z) := by
    unfold price; rw [source]
  have tgt : price P D e (t.h e) = 6*D + offset P D e.val + value P D (vertex y) := by
    unfold price; rw [ty,loc]
  have cash_eq := r.budget
  unfold cash at cash_eq
  have aff : offset P D e.val ≤ outside P D z.h z.i z.w := by omega
  have dest : (port P e (t.h e)).val = vertex y := by rw [ty,loc]
  have both : Both P D z y := by
    cases a : s.h e <;> cases b : t.h e <;> simp [a,b,port] at source dest diff
    · left
      refine ⟨rfl,rfl,rfl,?_,?_⟩
      · simp only [vertex,Prod.mk.injEq] at dest
        rw [source] at dest
        exact dest.2.symm
      · rwa [←source]
    · right
      refine ⟨rfl,rfl,rfl,?_,?_⟩
      · simp only [vertex,Prod.mk.injEq] at source
        rw [dest] at source
        exact source.2.symm
      · rw [←dest]; exact aff
  have neigh := both_arc large bits off r.wf legal both
  refine ⟨y,neigh,neighbor_wf neigh r.wf,loc,?_,?_⟩
  · funext f
    by_cases same : f = e
    · subst f
      unfold arrows
      cases b : t.h e <;> simp [port,b,vertex] at dest
      · rw [dest]
        simp [sel_current]
      · simp [sel_current,dest.1,← dest.2]
    · rw [←agree f same,r.orient]
      unfold arrows
      by_cases onPath : f.val.1 = z.i
      · have ne : f.val.2 ≠ e.val.2 := by
          intro eq
          exact same (Subtype.ext (Prod.ext (onPath.trans iv.symm) eq))
        rw [onPath,sel_current,show z.i = y.i from rfl,sel_current]
        simp only [decide_eq_decide]
        have srcd := congrArg Prod.snd source
        have tgtd := congrArg Prod.snd dest
        cases a : s.h e <;> cases b : t.h e <;> simp [a,b,port,vertex] at srcd tgtd diff <;> omega
      · simp [sel,y,onPath]
  · have := price_bound large e (s.h e)
    have := price_bound large e (t.h e)
    have := large.pos
    change (t.q:Int) = 6*D + outside P D z.h z.i z.w + value P D (vertex y)
    omega

theorem backward (large : Large P D) (bits : ∀ j, P.mutableBit j)
    (off : P.other = other P D) (r : Represents P D pad z s)
    (step : (board P D large).Step s t) :
    ∃ y, Neighbor P.scan z y ∧ Represents P D pad y t := by
  cases step with
  | plain o => exact back_plain large bits r _ o
  | turn e agree diff _ _ pay budget =>
    exact back_turn large bits off r e rfl rfl agree diff pay budget

end Mobile.Physical
