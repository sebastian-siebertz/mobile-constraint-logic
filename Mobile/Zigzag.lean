module
public import Std

@[expose] public section
/-!
# The zigzag in external-selection coordinates

Indices are integers. The right end has index `last = m + 1`. Every channel
has an external symbol; `none` denotes the writing vertex. On the moving
path the single selection is located at the agent. The marker is the only
external centre. The side carrying each external symbol is implicit in these
coordinates.

The theorem below works on this transition system. It does not construct
the embedding, or prove the identification with edge-by-edge MCL states.
It avoids shortest walks by assigning every failed test a cut through the
state graph. Tests away from their home cut can be arbitrary.
-/

namespace Mobile.Zigzag

/-- Symmetric reachability, including walks of length zero. -/
inductive Walk {α : Type} (r : α → α → Prop) (a : α) : α → Prop where
  | refl : Walk r a a
  | next {b c} : Walk r a b → (r b c ∨ r c b) → Walk r a c

namespace Walk
variable {α : Type} {r : α → α → Prop} {a b c : α}

theorem one (h : r a b) : Walk r a b := .next .refl (.inl h)

theorem trans (p : Walk r a b) (q : Walk r b c) : Walk r a c := by
  induction q with
  | refl => exact p
  | next _ step ih => exact .next ih step

theorem rev (p : Walk r a b) : Walk r b a := by
  induction p with
  | refl => exact .refl
  | next _ step ih => exact trans (.next .refl step.symm) ih
end Walk

abbrev Bits := Int → Bool
abbrev Tape := Int → Option Bool

def fill (x : Bits) : Tape := fun j => some (x j)
def readBits (w : Tape) : Bits := fun j => (w j).getD false
def erase (w : Tape) (j : Int) : Tape := fun i => if i = j then none else w i

@[simp] theorem read_fill (x : Bits) : readBits (fill x) = x := rfl
@[simp] theorem erase_same (w : Tape) (j : Int) : erase w j j = none := by simp [erase]

structure Scan where
  last : Int
  length : 3 ≤ last
  odd : last % 2 = 1
  mutableBit : Int → Prop
  /-- Score and threshold at the cut just before this test. -/
  score : Bits → Int → Int
  threshold : Int → Bool → Int
  mono : ∀ j, threshold j false ≤ threshold j true
  /-- Entrance permissions away from canonical cuts or with a pending write. -/
  other : Int → Int → Bool → Tape → Prop

variable (S : Scan)

def Channel (j : Int) := 0 < j ∧ j < S.last
def End (h : Int) := h = 0 ∨ h = S.last
def Valid (x : Bits) := ∀ j, x j = true → S.mutableBit j
def Pass (x : Bits) := ∀ j, Channel S j → S.threshold j (x j) ≤ S.score x j

abbrev Page := Int × Bits

/-- A rewrite is given one bit at a time. Bits outside the channel range
are unchanged. Whole-row rewrites decompose into finitely many of these. -/
inductive Row : Page → Page → Prop where
  | edit {h j x y} : End S h → Channel S j → j % 2 = h % 2 → S.mutableBit j →
      (∀ k, k ≠ j → x k = y k) → Row (h, x) (h, y)
  | cross {x} : Pass S x → Row (0, x) (S.last, x)

inductive Pos where
  | centre | R (s : Bool) | P | L (s : Bool)
  deriving DecidableEq

structure State where
  h : Int
  i : Int
  v : Pos
  w : Tape

def good (t : State) := End S t.h ∨ ∀ j, t.w j ≠ none

def Alone (w : Tape) := ∀ j k, w j = none → w k = none → j = k

def enter (h j : Int) (s : Bool) (w : Tape) : Prop :=
  (End S h ∧ (∀ k, w k ≠ none) ∨ (End S h ∨ j ≠ h) ∧ S.other h j s w) ∨
    j = h ∧ S.threshold j s ≤ S.score (readBits w) j

inductive Weight (h i : Int) (w : Tape) : Pos → Pos → Prop where
  | r0 : Channel S (i+1) → enter S h (i+1) false w → Weight h i w .centre (.R false)
  | p : S.mutableBit (i+1) → Weight h i w (.R false) .P
  | r1 : S.mutableBit (i+1) → enter S h (i+1) true w → Weight h i w .P (.R true)
  | l0 : Channel S (i-1) → Weight h i w .centre (.L false)
  | l1 : S.mutableBit (i-1) → Weight h i w (.L false) (.L true)

/-- Symmetrize these edges using `Walk`. Writing parity is the invariant
that the current path lies in the row opposite the marker. The conditions
`good` and `Alone` allow at most one external penalty on a paid step. -/
inductive Arc : State → State → Prop where
  | zig {h i w} : (i = h+1 ∨ h = i+1) →
      Arc ⟨h,i,.centre,w⟩ ⟨i,h,.centre,w⟩
  | paid {h i w a b} : good S ⟨h,i,a,w⟩ → Alone w → Weight S h i w a b →
      Arc ⟨h,i,a,w⟩ ⟨h,i,b,w⟩
  | link {h j s w} : Channel S j → j % 2 = h % 2 → w j = some s →
      Arc ⟨h,j-1,.R s,w⟩ ⟨h,j+1,.L s,w⟩
  | write {h j s w} : Channel S j → S.mutableBit j → j % 2 = h % 2 → w j = some s →
      Arc ⟨h,j-1,.P,w⟩ ⟨h,j+1,.L s,erase w j⟩

def endpoint (p : Page) : State :=
  ⟨p.1, if p.1 = 0 then 1 else p.1 - 1, .centre, fill p.2⟩

/-- A cut through channel j crosses precisely the entrance of R_s. -/
def beyond (v : Pos) (s : Bool) : Prop :=
  match v with
  | .R true => True
  | .P | .R false => s = false
  | _ => False

def right (t : State) (j : Int) : Prop :=
  j < t.h ∨ (j = t.h ∧ (j < t.i ∨
    (t.i = j-1 ∧ beyond t.v (readBits t.w j))))

def sameCuts (a b : State) : Prop :=
  readBits a.w = readBits b.w ∧
  ∀ j, Channel S j → S.score (readBits a.w) j < S.threshold j (readBits a.w j) →
    (right a j ↔ right b j)

theorem sameCuts.rev {a b} (r : sameCuts S a b) : sameCuts S b a := by
  refine ⟨r.1.symm, fun j hj hf => (r.2 j hj ?_).symm⟩
  rwa [r.1]

theorem paid_cuts {h i w a b} (f : Weight S h i w a b) :
    sameCuts S ⟨h,i,a,w⟩ ⟨h,i,b,w⟩ := by
  refine ⟨rfl, ?_⟩
  intro j hj fail
  simp only [right] at *
  by_cases eq : j = h
  · subst h
    by_cases near : i = j-1
    · have deny : ¬enter S j (i+1) (readBits w j) w := by
        have ij : i+1 = j := by omega
        simp [enter, ij, End]
        unfold Channel at hj
        omega
      cases f <;> cases bits : readBits w j <;> simp [bits, beyond] at * <;> grind
    · simp [near]
  · simp [eq]

theorem link_cuts {h j s w} (par : j % 2 = h % 2) (hw : w j = some s) :
    sameCuts S ⟨h,j-1,.R s,w⟩ ⟨h,j+1,.L s,w⟩ := by
  refine ⟨rfl, ?_⟩
  intro k _ _
  by_cases hk : j = k
  · subst k
    cases s <;> simp [right, beyond, readBits, hw] <;> omega
  · have e : j-1 ≠ k-1 := by omega
    simp [right, e, beyond] <;> omega

theorem zig_cuts {h i : Int} {w} (adj : i = h+1 ∨ h = i+1) :
    sameCuts S ⟨h,i,.centre,w⟩ ⟨i,h,.centre,w⟩ := by
  refine ⟨rfl, fun j _ _ => ?_⟩
  simp [right, beyond]
  omega

/-- The witness end can vary only when all tests pass, or during a rewrite. -/
def witness (p : Page) (t : State) : Prop :=
  ∃ e, End S e ∧ Walk (Row S) p (e, readBits t.w) ∧
    ∀ j, Channel S j → S.score (readBits t.w) j < S.threshold j (readBits t.w j) →
      (right t j ↔ e = S.last)

theorem at_end {t : State} (h : End S t.h) {j} (hj : Channel S j) :
    right t j ↔ t.h = S.last := by
  unfold right
  unfold Channel at hj
  unfold End at h
  omega

theorem witness_intro {p t} (h : End S t.h) (r : Walk (Row S) p (t.h,readBits t.w)) :
    witness S p t := ⟨_,h,r,fun _ hj _ => at_end S h hj⟩

theorem witness_end {p t} (h : End S t.h) (w : witness S p t) :
    Walk (Row S) p (t.h,readBits t.w) := by
  obtain ⟨e,he,r,cut⟩ := w
  by_cases eq : e = t.h
  · rwa [eq] at r
  have pass : Pass S (readBits t.w) := by
    intro j hj
    by_cases test : S.score (readBits t.w) j < S.threshold j (readBits t.w j)
    · have hiff := (at_end S h hj).symm.trans (cut j hj test)
      unfold End at h he
      omega
    · omega
  unfold End at h he
  rcases h with h | h <;> rcases he with he | he <;> rw [h] <;> rw [he] at r
  · exact r
  · exact .next r (.inr (.cross pass))
  · exact .next r (.inl (.cross pass))
  · exact r

theorem carry {p a b} (same : sameCuts S a b) :
    witness S p a → witness S p b := by
  rintro ⟨e,he,r,cut⟩
  refine ⟨e,he,?_,?_⟩
  · rwa [← same.1]
  · intro j hj fail
    rw [← same.1] at fail
    exact (same.2 j hj fail).symm.trans (cut j hj fail)

theorem carry_write {p h j w s} (ch : Channel S j) (editable : S.mutableBit j)
    (par : j % 2 = h % 2) (endh : End S h) :
    witness S p ⟨h,j-1,.P,w⟩ ↔ witness S p ⟨h,j+1,.L s,erase w j⟩ := by
  have edge : Row S (h,readBits w) (h,readBits (erase w j)) :=
    .edit endh ch par editable (by intro k ne; simp [readBits, erase, ne])
  constructor
  · intro wit
    apply witness_intro S endh
    exact .next (witness_end S endh wit) (.inl edge)
  · intro wit
    apply witness_intro S endh
    exact .next (witness_end S endh wit) (.inr edge)

theorem along {p a b} (step : Arc S a b) (gb : good S b) :
    witness S p a ↔ witness S p b := by
  cases step with
  | zig adj => exact ⟨carry S (zig_cuts S adj), carry S ((zig_cuts S adj).rev S)⟩
  | paid _ _ e => exact ⟨carry S (paid_cuts S e), carry S ((paid_cuts S e).rev S)⟩
  | link _ par hw => exact ⟨carry S (link_cuts S par hw), carry S ((link_cuts S par hw).rev S)⟩
  | @write h j s w ch editable par _ =>
    apply carry_write S ch editable par
    rcases gb with endh | clean
    · exact endh
    · exact absurd (erase_same w j) (clean j)

/-- Dirty interior states visited from good states are leaves. -/
def Neighbor (a b : State) := Arc S a b ∨ Arc S b a

theorem dirty_centre {a b} (bad : ¬good S a) (atC : a.v = .centre) (f : Neighbor S a b) :
    b = ⟨a.i,a.h,.centre,a.w⟩ := by
  rcases f with f | f <;> cases f <;> first | rfl | contradiction | exact absurd (by assumption) bad

def restore (w : Tape) (j : Int) (s : Bool) : Tape :=
  fun i => if i = j then some s else w i

theorem dirty_left {a b} {j s} (bad : ¬good S a) (atL : a.v = .L s)
    (idx : a.i = j+1) (missing : a.w j = none) (f : Neighbor S a b) :
    b = ⟨a.h,j-1,.P,restore a.w j s⟩ := by
  rcases f with f | f
  · cases f <;> first | contradiction | exact absurd (by assumption) bad
  · cases f with
    | zig => contradiction
    | paid paid _ _ => exact absurd paid bad
    | @link h k t w _ _ hw =>
      change k+1 = j+1 at idx
      have e : k = j := by omega
      subst k
      change w j = none at missing
      simp [missing] at hw
    | @write h k t w _ _ _ hw =>
      change k+1 = j+1 at idx
      have e : k = j := by omega
      subst k
      change Pos.L t = Pos.L s at atL
      cases atL
      have eq : restore (erase w j) j s = w := by
        funext i
        by_cases hi : i = j <;> simp [restore,erase,hi,hw]
      simp [eq]

theorem leaf {a b c} (ga : good S a) (bad : ¬good S b) (step : Neighbor S a b)
    (f : Neighbor S b c) : c = a := by
  rcases step with e | e
  · cases e with
    | zig => exact dirty_centre S bad rfl f
    | paid ok _ _ => exact absurd ok bad
    | link => exact absurd ga bad
    | @write h j s w ch editable par hw =>
      have uniq := @dirty_left S _ _ j s bad rfl rfl (erase_same w j) f
      have other := dirty_left S bad rfl rfl (erase_same w j)
        (.inr (.write ch editable par hw))
      exact uniq.trans other.symm
  · cases e with
    | zig => exact dirty_centre S bad rfl f
    | paid ok _ _ => exact absurd ok bad
    | link => exact absurd ga bad
    | @write h j s w _ _ _ _ =>
      rcases ga with he | clean
      · exact absurd (.inl he) bad
      · exact absurd (erase_same w j) (clean j)

theorem sound {p q} (hp : End S p.1) (hq : End S q.1)
    (path : Walk (Arc S) (endpoint p) (endpoint q)) : Walk (Row S) p q := by
  have inv : ∀ t, Walk (Arc S) (endpoint p) t →
      (good S t ∧ witness S p t) ∨
      (¬good S t ∧ ∃ a, good S a ∧ witness S p a ∧ Neighbor S a t) := by
    intro t walk
    induction walk with
    | refl => exact .inl ⟨.inl hp, witness_intro S hp .refl⟩
    | @next a b _ step ih =>
      rcases ih with ⟨ga,wa⟩ | ⟨bad,u,gu,wu,s⟩
      · by_cases gb : good S b
        · left
          refine ⟨gb,?_⟩
          rcases step with e | e
          · exact (along S e gb).mp wa
          · exact (along S e ga).mpr wa
        · right; exact ⟨gb,a,ga,wa,step⟩
      · rw [leaf S gu bad s step]
        exact .inl ⟨gu,wu⟩
  rcases inv _ path with ⟨_,w⟩ | ⟨bad,_⟩
  · exact witness_end S hq w
  · exact absurd (.inl hq) bad

/-! ## Realizing the abstract moves -/

def arrive (h i : Int) (x : Bits) : State := ⟨h,i,.centre,fill x⟩

theorem clean_paid {h i x a b} (e : Weight S h i (fill x) a b) :
    Walk (Arc S) ⟨h,i,a,fill x⟩ ⟨h,i,b,fill x⟩ :=
  .one (.paid (.inr (by simp [fill])) (by simp [Alone,fill]) e)

theorem to_R {h j x} (ch : Channel S j) (valid : Valid S x)
    (test : ∀ s, s = false ∨ s = x j → enter S h j s (fill x)) :
    Walk (Arc S) (arrive h (j-1) x) ⟨h,j-1,.R (x j),fill x⟩ := by
  have e0 := clean_paid S (h := h) (i := j-1) (x := x)
    (.r0 (by simpa using ch) (by simpa using test false (.inl rfl)))
  cases hx : x j
  · exact e0
  · have m : S.mutableBit (j-1+1) := by simpa using valid j hx
    exact e0.trans ((clean_paid S (.p m)).trans
      (clean_paid S (.r1 m (by simpa using test true (.inr hx.symm)))))

theorem to_L {h j x} (ch : Channel S j) (valid : Valid S x) :
    Walk (Arc S) (arrive h (j+1) x) ⟨h,j+1,.L (x j),fill x⟩ := by
  have e0 := clean_paid S (h := h) (i := j+1) (x := x) (.l0 (by simpa using ch))
  cases hx : x j
  · exact e0
  · exact e0.trans (clean_paid S (.l1 (by simpa using valid j hx)))

theorem over {h j x} (ch : Channel S j) (par : j % 2 = h % 2) (valid : Valid S x)
    (test : ∀ s, s = false ∨ s = x j → enter S h j s (fill x)) :
    Walk (Arc S) (arrive h (j-1) x) (arrive h (j+1) x) :=
  ((to_R S ch valid test).next (.inl (.link ch par rfl))).trans (to_L S ch valid).rev

theorem cross {x} (valid : Valid S x) (pass : Pass S x) :
    Walk (Arc S) (endpoint (0,x)) (endpoint (S.last,x)) := by
  have upto : ∀ n : Nat, (n:Int)+1 ≤ S.last →
      Walk (Arc S) (endpoint (0,x)) (arrive (n+1) n x) := by
    intro n
    induction n with
    | zero => intro _; exact .one (.zig (.inl rfl))
    | succ n ih =>
      intro le
      have ch : Channel S (n+1) := by unfold Channel; omega
      have go := over S ch rfl valid (by
        intro s hs
        right
        refine ⟨rfl, ?_⟩
        rw [read_fill]
        have p := pass _ ch
        rcases hs with rfl | rfl
        · cases eq : x (n+1)
          · rwa [eq] at p
          · rw [eq] at p
            exact Int.le_trans (S.mono _) p
        · exact p)
      rw [Int.add_sub_cancel] at go
      exact .next ((ih (by omega)).trans go) (.inl (.zig (.inl rfl)))
  have lim := S.length
  have proof := upto (S.last-1).toNat (by omega)
  rw [show ((S.last-1).toNat : Int) = S.last-1 by omega, Int.sub_add_cancel] at proof
  simpa [endpoint, show S.last ≠ 0 by omega, arrive] using proof

theorem at_end_over {h j x} (endh : End S h) (ch : Channel S j)
    (par : j % 2 = h % 2) (valid : Valid S x) :
    Walk (Arc S) (arrive h (j-1) x) (arrive h (j+1) x) :=
  over S ch par valid (fun _ _ => .inl (.inl ⟨endh,by simp [fill]⟩))

/-- Sweep the editable row two indices at a time. -/
theorem sweep {h x} (endh : End S h) (valid : Valid S x) {u v : Int}
    (hu : 0 ≤ u) (hv : v ≤ S.last) (le : u ≤ v)
    (par : (u+1) % 2 = h % 2) (par' : u % 2 = v % 2) :
    Walk (Arc S) (arrive h u x) (arrive h v x) := by
  have walk : ∀ n : Nat, u + 2*n ≤ S.last →
      Walk (Arc S) (arrive h u x) (arrive h (u + 2*n) x) := by
    intro n
    induction n with
    | zero => intro _; simp; exact .refl
    | succ n ih =>
      intro bound
      let j : Int := u + 2*n + 1
      have ch : Channel S j := by unfold Channel; dsimp [j]; omega
      have next := at_end_over S endh ch (by dsimp [j]; omega) valid
      rw [show j-1 = u+2*n by dsimp [j]; omega, show j+1 = u+2*(↑n.succ : Int) by
        dsimp [j]; omega] at next
      exact (ih (by omega)).trans next
  have e : v = u + 2*(((v-u)/2).toNat : Int) := by omega
  rw [e]
  exact walk _ (by omega)

theorem approach {h j x} (endh : End S h) (ch : Channel S j) (par : j % 2 = h % 2)
    (valid : Valid S x) :
    Walk (Arc S) (endpoint (h,x)) (arrive h (j-1) x) := by
  unfold Channel at ch
  have length := S.length
  have odd := S.odd
  rcases endh with eq | eq
  · subst h
    change Walk _ (arrive 0 1 x) _
    exact sweep S (.inl rfl) valid (by omega) (by omega) (by omega) (by omega) (by omega)
  · subst h
    have e : endpoint (S.last,x) = arrive S.last (S.last-1) x := by
      simp [endpoint, arrive, show S.last ≠ 0 by omega]
    rw [e]
    exact (sweep S (.inr rfl) valid (by omega) (by omega) (by omega) (by omega) (by omega)).rev

/-- Move from the given end to the pending-write state, having erased
the old external symbol. This is the first half of the paper's write. -/
theorem start_write {h j x} (endh : End S h) (ch : Channel S j)
    (par : j % 2 = h % 2) (editable : S.mutableBit j) (valid : Valid S x) :
    Walk (Arc S) (endpoint (h,x)) ⟨h,j+1,.L (x j),erase (fill x) j⟩ := by
  have p := approach S endh ch par valid
  have q := p.trans (clean_paid S (i := j-1) (x := x)
    (.r0 (by simpa using ch) (.inl (.inl ⟨endh,by simp [fill]⟩))))
  have u := q.trans (clean_paid S (.p (by simpa using editable)))
  exact .next u (.inl (.write ch editable par rfl))

theorem edit {h j x y} (endh : End S h) (ch : Channel S j)
    (par : j % 2 = h % 2) (editable : S.mutableBit j)
    (outside : ∀ k, k ≠ j → x k = y k) (vx : Valid S x) (vy : Valid S y) :
    Walk (Arc S) (endpoint (h,x)) (endpoint (h,y)) := by
  have px := start_write S endh ch par editable vx
  have py := start_write S endh ch par editable vy
  have eraseEq : erase (fill x) j = erase (fill y) j := by
    funext k
    by_cases h : k = j
    · simp [h]
    · simp [erase, fill, h, outside k h]
  rw [← eraseEq] at py
  have bridge : Walk (Arc S) ⟨h,j+1,.L false,erase (fill x) j⟩
      ⟨h,j+1,.L true,erase (fill x) j⟩ := by
    refine .one (.paid (.inl endh) ?_ (.l1 (by simpa using editable)))
    simp [Alone, erase, fill]
  apply px.trans
  refine Walk.trans ?_ py.rev
  cases x j <;> cases y j <;> first | exact .refl | exact bridge | exact bridge.rev

theorem edit_valid {x y : Bits} {j} (editable : S.mutableBit j)
    (outside : ∀ k, k ≠ j → x k = y k) (vx : Valid S x) : Valid S y := by
  intro k hk
  by_cases ne : k = j
  · rwa [ne]
  · exact vx k ((outside k ne).trans hk)

theorem complete {p q} (valid : Valid S p.2) (path : Walk (Row S) p q) :
    Walk (Arc S) (endpoint p) (endpoint q) := by
  suffices Valid S q.2 ∧ Walk (Arc S) (endpoint p) (endpoint q) from this.2
  induction path with
  | refl => exact ⟨valid, .refl⟩
  | next _ step ih =>
    obtain ⟨vx,prev⟩ := ih
    rcases step with r | r
    · cases r with
      | cross pass => exact ⟨vx,prev.trans (cross S vx pass)⟩
      | edit endh ch par editable same =>
        have vy := edit_valid S editable same vx
        exact ⟨vy,prev.trans (edit S endh ch par editable same vx vy)⟩
    · cases r with
      | cross pass => exact ⟨vx,prev.trans (cross S vx pass).rev⟩
      | edit endh ch par editable same =>
        have vy := edit_valid S editable (fun k ne => (same k ne).symm) vx
        exact ⟨vy,prev.trans (edit S endh ch par editable same vy vx).rev⟩

/-- Zigzag scan in external-selection coordinates. -/
theorem zigzag_scan {p q} (hp : End S p.1) (hq : End S q.1) (valid : Valid S p.2) :
    Walk (Arc S) (endpoint p) (endpoint q) ↔ Walk (Row S) p q :=
  ⟨sound S hp hq, complete S valid⟩


/-! ## Supporting arithmetic and placement invariants -/

theorem opposite {p t} (r : Walk (Arc S) (endpoint p) t) :
    t.i % 2 ≠ t.h % 2 := by
  induction r with
  | refl =>
    simp only [endpoint]
    split <;> omega
  | next _ step ih =>
    rcases step with a | a <;> cases a <;> simp only at * <;> omega

/-- On a weighted line, bit k is the head of the edge k to k+1, with
true denoting the right endpoint. -/
def towards (i k : Int) : Bool := decide (k < i)

theorem shift (i k : Int) :
    towards (i+1) k = if k = i then !(towards i k) else towards i k := by
  by_cases e : k = i
  · subst k
    simp [towards, show i < i+1 by omega]
  · simp [towards, e]
    omega

theorem unique_selection {x i n : Int} (hx : 0 ≤ x ∧ x ≤ n) (hi : 0 ≤ i ∧ i ≤ n) :
    ((0 < x → towards i (x-1) = true) ∧ (x < n → towards i x = false)) ↔ x = i := by
  simp [towards]; omega

/-- The anchor of a row is the marker or the current path. A channel to its
left has its external record on the R arm. -/
def onR (h i k : Int) : Prop := k < if k % 2 = h % 2 then i else h

theorem at_cut {h i j k : Int} (cut : (i = j-1 ∧ h = j) ∨ (i = j ∧ h = j-1)) :
    onR h i k ↔ k < j := by
  unfold onR
  split <;> omega

/-- At either orientation of the adjacent pair of anchors, the clean
external channel sum is the running score. -/
theorem sum_at_cut {h i j : Int} (cut : (i = j-1 ∧ h = j) ∨ (i = j ∧ h = j-1))
    (l r : Int → Bool → Int) (x : Bits) (indices : List Int) :
    1 + (indices.map (fun k => if k < (if k % 2 = h % 2 then i else h)
      then r k (x k) else l k (x k))).sum =
    1 + (indices.map (fun k => if k < j then r k (x k) else l k (x k))).sum := by
  have eq : ∀ k, (k < if k % 2 = h % 2 then i else h) ↔ k < j :=
    fun _ => at_cut cut
  simp [eq]

/-- Selection potential, payment cancellation, and refund. Here external
includes the constant one, and p and q are the old and new selected values. -/
theorem potential (D external t p q : Int) :
    (6*D+t+p ≤ 6*D+external+p ↔ t ≤ external) ∧
    6*D+external+p-(6*D+t+p)+(6*D+t+q) = 6*D+external+q := by omega

/-- The three rows of the permission table. `loss` is the sum of penalty
magnitudes, so two penalties cost at least 4D. -/
theorem penalty_table {D u f : Int} (bound : -D < u ∧ u < D)
    (margin : -D < u-f ∧ u-f < D) :
    (-2*D+f ≤ u ∧ -3*D ≤ u) ∧
    ((-2*D+f ≤ u-2*D ↔ f ≤ u) ∧ -3*D ≤ u-2*D) ∧
    (∀ loss, 4*D ≤ loss → u-loss < -2*D+f ∧ u-loss < -3*D) := by
  refine ⟨by omega, by omega, ?_⟩
  intro loss h
  omega

end Mobile.Zigzag
