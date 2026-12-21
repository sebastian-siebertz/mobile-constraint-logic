module
public import Mobile.Graph
public import Mobile.Scale

/-! # Independent sets specified by path entries and interlock interiors -/
@[expose] public section
noncomputable section
namespace Mobile.Board.Build
open Interlock Sum Path
open scoped Classical
variable {W E : Type} {G : Board W E} {A P : ℕ} {hp : 0 < P}

theorem bit (s : Bits) (i : ℕ) : 0 ≤ entry s i ∧ entry s i ≤ 1 := by
  induction s generalizing i with
  | nil => simp [entry]
  | cons b s ih => cases i <;> cases b <;> simp [entry,ih]

theorem beyond {s : Bits} {i : ℕ} (h : s.length ≤ i) : entry s i = 0 := by
  induction s generalizing i with
  | nil => simp [entry]
  | cons _ s ih => cases i <;> simp_all [entry]

theorem zero {s : Bits} (h : s.head? ≠ some true) : entry s 0 = 0 := by
  cases s with
  | nil => rfl
  | cons b _ => cases b <;> simp_all [entry]

theorem consecutive {s : Bits} (h : Valid s) (i : ℕ) :
    entry s i + entry s (i+1) ≤ 1 := by
  induction s generalizing i with
  | nil => simp [entry]
  | cons b s ih =>
    cases i with
    | zero =>
      cases b
      · simpa [entry] using (bit s 0).2
      · simp [entry, zero (show s.head? ≠ some true from h.1)]
    | succ i =>
      cases b
      · exact ih h i
      · exact ih h.2 i

abbrev Line (W : Type) := W → ℕ → ℤ
abbrev Locks (E : Type) := E → Placement

structure Checks (G : Board W E) (A : ℕ) (f : Line W) (l : Locks E) : Prop where
  range : ∀ w i, 0 ≤ f w i ∧ f w i ≤ 1
  next : ∀ w i, f w i + f w (i+1) ≤ 1
  ends : ∀ w z, w ≠ z → f w 0 + f z 0 ≤ 1
  legal : ∀ e, Legal (CapL G A e) (CapR G A e) (l e)
  clear : ∀ e b, f (G.port e b) 0 = 1 → Clear (l e) (side b)

def raw (f : Line W) (l : Locks E) : Node G A P → ℤ
  | inl (w,i) => f w i.val
  | inr ⟨e,v⟩ => l e v.val

variable {f : Line W} {l : Locks E}

theorem Checks.range' (a : Checks G A f l) (v : Node G A P) :
    0 ≤ raw f l v ∧ raw f l v ≤ 1 := by
  rcases v with ⟨w,i⟩|⟨e,v⟩
  · exact a.range w _
  · exact (a.legal e).bit _

theorem interior_or_side {a b : ℕ} {p : V} (h : Inside a b p) :
    interior p = 1 ∨ ∃ i, p = side i := by
  cases p <;> simp_all [interior,Inside,side]

theorem raw_core (hp : 0 < P) (e : E) (p : V) (ip : InLock G A e p)
    (c : interior p = 1) : raw f l (embed G A P hp e p) = l e p := by
  simp [embed, ip, c,raw]

theorem Checks.seam (a : Checks G A f l) {e : E} {p : V}
    (ip : InLock G A e p) (c : interior p = 1) {b : Bool} (ad : Adj (side b) p) :
    raw f l (embed G A P hp e (side b)) + raw f l (embed G A P hp e p) ≤ 1 := by
  rw [raw_core hp e p ip c,embed_side]
  change f (G.port e b) 0 + l e p ≤ 1
  have := a.range (G.port e b) 0
  have := (a.legal e).bit p
  by_cases t : f (G.port e b) 0 = 1
  · rw [a.clear e b t p c ad]; omega
  · omega

theorem Checks.indep (a : Checks G A f l) (u v : Node G A P) (m : Link G A P hp u v) :
    raw f l u + raw f l v ≤ 1 := by
  cases m with
  | path w i j st =>
    simp only [raw]
    rcases st with st|st
    · rw [← st]; exact a.next w _
    · rw [← st,add_comm]; exact a.next w _
  | plain w z n _ => exact a.ends w z n
  | lock e p q ip iq ad n =>
    rcases interior_or_side ip with c|⟨b,rfl⟩ <;>
      rcases interior_or_side iq with d|⟨t,rfl⟩
    · rw [raw_core hp e p ip c,raw_core hp e q iq d]
      rcases ad with ad|ad
      · exact (a.legal e).indep ad (by rintro i rfl; contradiction)
      · rw [add_comm]
        exact (a.legal e).indep ad (by rintro i rfl; contradiction)
    · rw [add_comm]; exact a.seam ip c ad.rev
    · exact a.seam iq d ad
    · rw [embed_side,embed_side] at n ⊢
      exact a.ends _ _ (fun h => n (congrArg _ h))

def make (G : Board W E) (A : ℕ) (positive : 0 < P) (f : Line W) (l : Locks E) :
    (graph G A P positive).Placement :=
  if a : Checks G A f l then
    ⟨fun v => (raw f l v).toNat, fun v => by have := a.range' v; omega,
     fun u v h => by
       have := a.range' u
       have := a.range' v
       have := a.indep u v (hp := positive) h
       omega⟩
  else ⟨fun _ => 0, by simp, by simp⟩

theorem Checks.occ (a : Checks G A f l) (hp : 0 < P) (v : Node G A P) :
    ((make G A hp f l).occ v : ℤ) = raw f l v := by
  simp [make,a,(a.range' v).1]

theorem ext {s t : (graph G A P hp).Placement} (h : ∀ v, (s.occ v : ℤ) = t.occ v) :
    s = t := by
  cases s; cases t; congr; funext v; exact_mod_cast h v

def std (P d : ℕ) := entry (standard P d)
def single (P : ℕ) (x : W) (d : ℕ) : Line W :=
  fun w => std P (if w = x then d else 0)

def full (G : Board W E) (A : ℕ) (h : E → Bool) : Locks E :=
  fun e => let a := CapL G A e; let b := CapR G A e
           place a b (if h e then fullY a b else fullX a)

def emptyLock (G : Board W E) (A : ℕ) (e : E) :=
  place (CapL G A e) (CapR G A e) (neutral (CapL G A e))

theorem full_legal (G : Board W E) (A : ℕ) (h : E → Bool) (e : E) :
    Legal (CapL G A e) (CapR G A e) (full G A h e) ∧ Clear (full G A h e) (side (h e)) := by
  have pos : 0 < CapR G A e := by unfold CapR; have := G.positive e true; omega
  unfold full
  cases h e
  · exact ⟨(fullX_spec _ _).1,(fullX_spec _ _).2.2.1⟩
  · exact ⟨(fullY_spec _ _ pos).1,(fullY_spec _ _ pos).2.2.1⟩

theorem std_zero {d : ℕ} (hd : d ≤ P) : std P d 0 = 0 :=
  zero (standard_spec P d hd).2.2.2

theorem single_ok {d : ℕ} (hd : d ≤ P) (x : W)
    (leg : ∀ e, Legal (CapL G A e) (CapR G A e) (l e)) :
    Checks G A (single P x d) l := by
  have z (w : W) : single P x d w 0 = 0 := std_zero (by split <;> omega)
  exact ⟨fun _ _ => bit _ _,fun _ _ => consecutive (standard_spec _ _ (by split <;> omega)).2.2.1 _,
    by intros; simp [z],leg,by intros; simp_all only [zero_ne_one]⟩

/-- Lift a local change. Only indices at which occupancy actually changes
need a representative. Everything off the chart stays fixed. -/
theorem liftDelta {K : Type} [DecidableEq K] {s t : (graph G A P hp).Placement}
    (index : Node G A P → Option K) (delta : K → ℤ)
    (inj : ∀ i j k, index i = some k → index j = some k → i = j)
    (cover : ∀ k, delta k ≠ 0 → ∃ i, index i = some k)
    (readout : ∀ v, (t.occ v : ℤ) - s.occ v = ((index v).map delta).getD 0)
    (p q : K)
    (adj : ∀ i j, index i = some p → index j = some q → i ≠ j → Link G A P hp i j)
    (step : ∀ r, delta r = (if r = q then 1 else 0) - (if r = p then 1 else 0)) :
    (graph G A P hp).Reach s t := by
  by_cases pq : p = q
  · have eq : s = t := by
      apply ext
      intro v
      have := readout v
      cases h : index v <;> simp [h, step, pq] at this <;> omega
    rw [eq]
  obtain ⟨i,hi⟩ := cover p (by simp [step,pq])
  obtain ⟨j,hj⟩ := cover q (by simp [step,Ne.symm pq])
  have ne : i ≠ j := by rintro rfl; exact pq (Option.some.inj (hi.symm.trans hj))
  refine .single ⟨i,j,adj i j hi hj ne,?_⟩
  intro v
  have d := readout v
  by_cases u : v = i
  · subst v; simp [hi,step,pq] at d
    simp [ne]; omega
  by_cases w : v = j
  · subst v; simp [hj,step,Ne.symm pq] at d
    simp [u]; omega
  have e : (t.occ v : ℤ) - s.occ v = 0 := by
    rw [d]
    cases h : index v with
    | none => rfl
    | some k =>
      have kp : k ≠ p := by rintro rfl; exact u (inj _ _ _ h hi)
      have kq : k ≠ q := by rintro rfl; exact w (inj _ _ _ h hj)
      simp [step,kp,kq]
  simp [u,w]; omega

end Mobile.Board.Build
