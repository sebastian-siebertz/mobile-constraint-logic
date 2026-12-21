module
public import Mobile.RoutineLoad

/-! # Sliding along joined private paths

The path at x runs backwards in the joined list; its port is at position
2P−1. The path at y starts at the next position. We allow either an
ordinary edge or the boundary edge of an unloaded interlock.
-/
@[expose] public section
noncomputable section
namespace Mobile.Board.Build
open Interlock Sum Path
open scoped Classical
variable {W E : Type} {G : Board W E} {A P : ℕ} {hp : 0 < P}
  {x y : W} {s t : Bits} {l : Locks E}

def lane (P : ℕ) (x y : W) (s : Bits) : Line W :=
  fun w i => if w = x then if i < 2*P then entry s (2*P-1-i) else 0
    else if w = y then entry s (2*P+i) else std P 0 i

def slot (x y : W) : Node G A P → Option ℕ
  | inl (w,i) => if w = x then some (2*P-1-i.val) else if w = y then some (2*P+i.val) else none
  | inr _ => none

variable {i j : Node G A P} {p q : ℕ}

theorem slot_cases (h : slot x y i = some p) :
    (∃ k : Fin (2*P), i = inl (x,k) ∧ p = 2*P-1-k.val) ∨
    (∃ k : Fin (2*P), i = inl (y,k) ∧ p = 2*P+k.val) := by
  rcases i with ⟨w,k⟩|r
  · simp only [slot] at h
    split at h
    · exact .inl ⟨k,by simp_all,(Option.some.inj h).symm⟩
    · split at h
      · exact .inr ⟨k,by simp_all,(Option.some.inj h).symm⟩
      · contradiction
  · contradiction

theorem slot_inj (hi : slot x y i = some p) (hj : slot x y j = some p) : i = j := by
  rcases slot_cases hi with ⟨m,rfl,hm⟩|⟨m,rfl,hm⟩ <;>
    rcases slot_cases hj with ⟨n,rfl,hn⟩|⟨n,rfl,hn⟩ <;> simp only [inl.injEq,Prod.mk.injEq] <;> grind

theorem slot_cover (neq : x ≠ y) (hk : p < 4*P) :
    ∃ i : Node G A P, slot x y i = some p := by
  by_cases k : p < 2*P
  · exact ⟨inl (x,⟨2*P-1-p,by omega⟩),by simp [slot]; omega⟩
  · exact ⟨inl (y,⟨p-2*P,by omega⟩),by simp [slot,neq.symm]; omega⟩

theorem slot_adj (bridge : Link G A P hp (portId G A P hp x) (portId G A P hp y))
    (near : p+1=q ∨ q+1=p) (hi : slot x y i = some p) (hj : slot x y j = some q) :
    Link G A P hp i j := by
  rcases slot_cases hi with ⟨m,rfl,hm⟩|⟨m,rfl,hm⟩ <;>
    rcases slot_cases hj with ⟨n,rfl,hn⟩|⟨n,rfl,hn⟩
  · exact .path _ _ _ (by omega)
  · rw [show m = ⟨0,by omega⟩ from Fin.ext (by simp; omega),
        show n = ⟨0,by omega⟩ from Fin.ext (by simp; omega)]
    exact bridge
  · rw [show m = ⟨0,by omega⟩ from Fin.ext (by simp; omega),
        show n = ⟨0,by omega⟩ from Fin.ext (by simp; omega)]
    exact (graph G A P hp).symm bridge
  · exact .path _ _ _ (by omega)

/-- Neither port has an occupied neighbor in any interlock interior. -/
structure Unobstructed (G : Board W E) (A : ℕ) (x y : W) (l : Locks E) : Prop where
  legal : ∀ e, Legal (CapL G A e) (CapR G A e) (l e)
  clear : ∀ e b, G.port e b = x ∨ G.port e b = y → Clear (l e) (side b)

theorem lane_bit (P : ℕ) (x y : W) (s : Bits) (w : W) (i : ℕ) :
    0 ≤ lane P x y s w i ∧ lane P x y s w i ≤ 1 := by
  unfold lane
  split_ifs <;> first | exact bit _ _ | omega

theorem lane_ok (hp : 0 < P) (free : Unobstructed G A x y l)
    (hs : Valid s) : Checks G A (lane P x y s) l := by
  have stand := (standard_spec P 0 (Nat.zero_le P)).2.2.1
  have start := std_zero (Nat.zero_le P)
  refine ⟨lane_bit _ _ _ _,?_,?_,free.legal,?_⟩
  · intro w i
    unfold lane
    by_cases h : w = x
    · subst w
      by_cases endpt : i + 1 < 2*P
      · simp only [ite_true,show i < 2*P by omega,endpt]
        have := consecutive hs (2*P-1-(i+1))
        rw [show 2*P-1-(i+1)+1 = 2*P-1-i by omega] at this
        omega
      · have := bit s (2*P-1-i)
        split_ifs <;> first | omega | contradiction
    · simp only [h,ite_false]
      split
      · exact consecutive hs (2*P+i)
      · exact consecutive stand i
  · intro w z nz
    have := consecutive hs (2*P-1)
    rw [show 2*P-1+1 = 2*P by omega] at this
    have := bit s (2*P-1)
    have := bit s (2*P)
    simp only [lane,show 0 < 2*P by omega,ite_true,Nat.sub_zero,Nat.add_zero,start]
    grind
  · intro e b occ
    apply free.clear e b
    by_contra! h
    simp [lane,h.1,h.2,start] at occ


theorem lane_step (neq : x ≠ y)
    (bridge : Link G A P hp (portId G A P hp x) (portId G A P hp y))
    (free : Unobstructed G A x y l) (hs : Valid s) (ht : Valid t)
    (le : s.length = 4*P) (m : Shift s t) :
    (graph G A P hp).Reach (make G A hp (lane P x y s) l) (make G A hp (lane P x y t) l) := by
  obtain ⟨p,q,d,eq⟩ := shift_delta m
  have lt := m.length.symm.trans le
  refine liftDelta (slot x y) (fun k => entry t k - entry s k)
    (fun _ _ _ => slot_inj) ?_ ?_ p q (fun _ _ a b _ => slot_adj bridge d a b) eq
  · intro k diff
    apply slot_cover neq
    by_contra! h
    simp [beyond (show s.length ≤ k by omega),beyond (show t.length ≤ k by omega)] at diff
  · intro node
    rw [(lane_ok hp free ht).occ,(lane_ok hp free hs).occ]
    rcases node with ⟨w,i⟩|r
    · by_cases eq : w = x
      · simp [eq,slot,raw,lane,i.isLt]
      · by_cases eq' : w = y <;> simp [eq,eq',Ne.symm neq,slot,raw,lane]
    · simp [slot,raw]

theorem lane_steps (neq : x ≠ y)
    (bridge : Link G A P hp (portId G A P hp x) (portId G A P hp y))
    (free : Unobstructed G A x y l) (le : s.length = 4*P) (m : Steps s t) :
    (graph G A P hp).Reach (make G A hp (lane P x y s) l) (make G A hp (lane P x y t) l) := by
  have len {r} (w : Steps s r) : r.length = 4*P := by
    induction w with
    | refl => exact le
    | snoc _ shift _ ih => exact shift.length.symm.trans ih
  induction m with
  | refl => exact .refl
  | snoc w shift valid ih => exact ih.trans (lane_step neq bridge free w.valid valid (len w) shift)

theorem entry_get (s : Bits) (i : ℕ) (hi : i < s.length) :
    entry s i = if s[i] then 1 else 0 := by
  induction s generalizing i with
  | nil => simp at hi
  | cons c cs ih =>
    cases i
    · rfl
    · exact ih _ (by simp at hi; omega)

theorem lane_left {d e : ℕ} (hd : d ≤ P) (i : ℕ) (hi : i < 2*P) :
    entry (joined P d e) (2*P-1-i) = std P d i := by
  have h := (standard_spec P d hd).1
  unfold joined std
  rw [entry_get _ _ (by simp [h]; omega),List.getElem_append_left (by simp [h]; omega),
      List.getElem_reverse,entry_get _ i (by omega)]
  simp [show (standard P d).length - 1 - (2*P-1-i) = i by omega]

theorem lane_right {d e : ℕ} (hd : d ≤ P) (he : e ≤ P) (i : ℕ) :
    entry (joined P d e) (2*P+i) = std P e i := by
  have h := (standard_spec P d hd).1
  have g := (standard_spec P e he).1
  unfold joined std
  by_cases hi : i < 2*P
  · rw [entry_get _ _ (by simp [h,g]; omega),List.getElem_append_right (by simp [h]),
        entry_get _ i (by omega)]
    simp [h]
  · rw [beyond (by simp [h,g]; omega), beyond (by omega)]


theorem lane_standard (neq : x ≠ y) {d e : ℕ} (hd : d ≤ P) (he : e ≤ P) :
    lane P x y (joined P d e) =
      fun w => std P (if w = x then d else if w = y then e else 0) := by
  funext w i
  by_cases hx : w = x
  · subst w
    simp only [lane,ite_true]
    split
    · exact lane_left hd i (by assumption)
    · exact (beyond (s := standard P d) (i := i) (by rw [(standard_spec _ _ hd).1]; omega)).symm
  · by_cases hy : w = y
    · subst w; simp [lane,Ne.symm neq,lane_right hd he]
    · simp [lane,hx,hy]

theorem complete_transfer (neq : x ≠ y)
    (bridge : Link G A P hp (portId G A P hp x) (portId G A P hp y))
    (free : Unobstructed G A x y l) (d : ℕ) (hd : d ≤ P) :
    (graph G A P hp).Reach (make G A hp (single P x d) l) (make G A hp (single P y d) l) := by
  obtain ⟨hl,hn,hv⟩ := joined_spec hd (Nat.zero_le _)
  obtain ⟨hl',hn',hv'⟩ := joined_spec (Nat.zero_le _) hd
  have move := lane_steps neq bridge free hl (rearrange hv hv' (by omega) (by omega))
  rw [lane_standard neq hd (Nat.zero_le P),lane_standard neq (Nat.zero_le P) hd] at move
  have finish : (fun w => std P (if w = x then 0 else if w = y then d else 0)) = single P y d := by
    funext w; by_cases e : w = x <;> simp [single,e,neq]
  simp only [finish,ite_self] at move
  exact move

theorem paths (G : Board W E) (A : ℕ) (hp : 0 < P) (h : E → Bool) (x y : W) (q : ℕ)
    (m : G.Ordinary h x y) (hd : A + q ≤ P) :
    (graph G A P hp).Reach (encode G A hp ⟨h,x,q⟩) (encode G A hp ⟨h,y,q⟩) := by
  by_cases neq : x = y
  · subst y; exact .refl
  refine complete_transfer neq (.plain x y neq m.2.2)
    (l := full G A h) ⟨fun e => (full_legal G A h e).1,?_⟩ _ hd
  intro e b touch
  have eq : h e = b := touch.elim (m.1 e b) (m.2.1 e b)
  rw [← eq]; exact (full_legal G A h e).2

theorem across (G : Board W E) (A : ℕ) (hp : 0 < P)
    (ne : ∀ e, G.port e false ≠ G.port e true)
    (h k : E → Bool) (e : E) (d : ℕ) (off : AgreesOff e h k) (flip : h e ≠ k e)
    (l : G.Available h (G.port e (h e))) (r : G.Available k (G.port e (k e)))
    (hd : d ≤ P) :
    (graph G A P hp).Reach (idle G A hp h e (G.port e (h e)) d)
      (idle G A hp k e (G.port e (k e)) d) := by
  have diff : G.port e (h e) ≠ G.port e (k e) := by
    generalize h e = b at *
    generalize k e = c at *
    cases b <;> cases c <;> first | contradiction | exact ne e | exact (ne e).symm
  have bridge : Link G A P hp (portId G A P hp (G.port e (h e)))
      (portId G A P hp (G.port e (k e))) := by
    rw [← embed_side,← embed_side]
    apply Link.lock
    · cases h e <;> trivial
    · cases k e <;> trivial
    · generalize h e = b at *
      generalize k e = c at *
      cases b <;> cases c <;> first | contradiction | exact .inl .xy | exact .inr .xy
    · simp [portId,diff]
  have same : replace k G A e (emptyLock G A e) = replace h G A e (emptyLock G A e) := by
    funext j
    by_cases hj : j = e
    · simp [replace,hj]
    · simp [replace,hj,full,off j hj]
  unfold idle
  rw [same]
  refine complete_transfer diff bridge ⟨?_,?_⟩ _ hd
  · intro j
    by_cases hj : j = e
    · subst j; simpa [replace,emptyLock] using (neutral_spec (CapL G A e) (CapR G A e)).1
    · simpa [replace,hj] using (full_legal G A h j).1
  · intro j b touch
    by_cases hj : j = e
    · subst j
      obtain ⟨_,_,cx,cy⟩ := neutral_spec (CapL G A e) (CapR G A e)
      simp [replace,emptyLock]; cases b; exact cx; exact cy
    · have eq : h j = b := touch.elim (l j b) (fun u => (off j hj).trans (r j b u))
      rw [← eq]
      simpa [replace,hj] using (full_legal G A h j).2

end Mobile.Board.Build
