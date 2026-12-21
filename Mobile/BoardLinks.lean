module
public import Mobile.BoardOrdinary

@[expose] public section
/-! # Reconstruction of a coordinate swap from an ordinary move -/
namespace Mobile.Physical
open Score Zigzag
variable {P : Program} {pad : Bits} {z : Z}
variable {h i j : Int} {w t : Tape} {s : Bool} {a : Option Bool}

def Swappable (P : Program) (z : Z) (x : Pair) :=
  ∃ y, (Swap P z y ∨ Swap P y z) ∧ vertex y = x

theorem swap_centres (_wf : WF P pad z) (fromEq : vertex z = (i,0))
    (adj : i = j+1 ∨ j = i+1) (dest : sel z j = 0) : Swappable P z (j,0) := by
  obtain ⟨h,k,v,w⟩ := z
  have eq := sel_zero dest
  simp only [vertex,Prod.mk.injEq] at fromEq
  have ev : v = .centre := depth_inj fromEq.2
  have ei : k = i := fromEq.1
  change j = k ∨ j = h at eq
  have eh : h = j := by omega
  subst v k h
  exact ⟨_,.inl (.zig adj),rfl⟩

theorem swap_right (wf : WF P pad z) (fromEq : vertex z = (j-1,rdepth a))
    (allow : a = none ∨ a = some s) (dest : sel z (j+1) = ldepth (some s)) :
    Swappable P z (j+1,ldepth (some s)) := by
  obtain ⟨h,i,v,w⟩ := z
  simp only [vertex,Prod.mk.injEq] at fromEq
  have ev : v = rp a := depth_inj (fromEq.2.trans (rp_eq a).symm)
  have ei := fromEq.1
  subst i v
  have par : j % 2 = h % 2 := by
    have := wf.parity
    simp only at this
    omega
  have ch : Channel P.scan j := by
    have agent := wf.current
    simp only [Allowed,vertex,rp_eq] at agent
    have := rdepth_range a
    unfold Channel
    omega
  have left : ¬onR h (j-1) j := by simp [onR,par]
  rw [sel_L wf left] at dest
  have old : w j = some s := by
    have filled : w j ≠ none := fun e => left (wf.pending j e)
    change ldepth (w j) = ldepth (some s) at dest
    cases t : w j with
    | none => contradiction
    | some b => cases b <;> cases s <;> simp [ldepth,t] at *
  let t : Tape := fun k => if k = j then a else w k
  exact ⟨_,.inl (.across (t := t) ch par old (by simp [t]) allow
    (by intro k ne; simp [t,ne])),congrArg (Prod.mk _) (lp_eq s)⟩

theorem swap_left (wf : WF P pad z) (fromEq : vertex z = (j+1,ldepth (some s)))
    (allow : a = none ∨ a = some s) (dest : sel z (j-1) = rdepth a) :
    Swappable P z (j-1,rdepth a) := by
  obtain ⟨h,i,v,w⟩ := z
  simp only [vertex,Prod.mk.injEq] at fromEq
  have ev : v = .L s := depth_inj (fromEq.2.trans (lp_eq s).symm)
  have ei := fromEq.1
  subst i v
  have par : j % 2 = h % 2 := by
    have := wf.parity
    simp only at this
    omega
  have ch : Channel P.scan j := by
    have agent := wf.current
    simp only [Allowed,vertex,lp_eq] at agent
    have := ldepth_range (some s)
    unfold Channel
    omega
  have right : onR h (j+1) j := by simp [onR,par]
  rw [sel_R wf right] at dest
  let t : Tape := fun k => if k = j then some s else w k
  exact ⟨_,.inr (.across (w := t) ch par (by simp [t]) (rdepth_inj dest) allow
    (by intro k ne; simp [t,ne])),congrArg (Prod.mk _) (rp_eq a)⟩

theorem swap_back (wf : WF P pad z) {x y : Pair} (fromEq : vertex z = x)
    (link : Link x y ∨ Link y x) (dest : sel z y.1 = y.2) : Swappable P z y := by
  rcases link with lk|lk
  · cases lk with
    | zig i => exact swap_centres wf fromEq (.inr rfl) dest
    | match0 j => exact swap_right (j := j) (a := some false) (s := false) wf fromEq (.inr rfl) dest
    | match1 j => exact swap_right (j := j) (a := some true) (s := true) wf fromEq (.inr rfl) dest
    | write0 j => exact swap_right (j := j) (a := none) (s := false) wf fromEq (.inl rfl) dest
    | write1 j => exact swap_right (j := j) (a := none) (s := true) wf fromEq (.inl rfl) dest
  · cases lk with
    | zig i => exact swap_centres wf fromEq (.inl rfl) dest
    | match0 j => exact swap_left (j := j) (s := false) wf fromEq (.inr rfl) dest
    | match1 j => exact swap_left (j := j) (s := true) wf fromEq (.inr rfl) dest
    | write0 j => exact swap_left (j := j) (s := false) wf fromEq (.inl rfl) dest
    | write1 j => exact swap_left (j := j) (s := true) wf fromEq (.inl rfl) dest

end Mobile.Physical
