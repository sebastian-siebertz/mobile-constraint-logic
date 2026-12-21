module
public import Mobile.Model
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Recovering a walk (§4.5) from the local free-space projection of slides.
A bin is a private path (inl) or an interlock interior (inr). At nonpositive
load the bit of that interlock is arbitrary. -/
@[expose] public section
namespace Mobile
open Finset Relation Sum
structure Frame (V E : Type) where
  h : E → Bool
  free : V ⊕ E → ℕ

namespace Board
variable {V E : Type} (G : Board V E) (A : ℕ)

def owner (h : E → Bool) : V ⊕ E → V
  | inl v => v
  | inr e => G.port e (h e)

def OpenAt (p : Frame V E) (e : E) := A + G.peak e ≤ p.free (inr e)
def Closed (p : Frame V E) := ∀ e, ¬ G.OpenAt A p e
def Bound (p : Frame V E) := ∀ e, G.gap p.h e ≤ p.free (inr e)

open scoped Classical in
def Transfer (p t : Frame V E) (i j : V ⊕ E) :=
  ∀ b, p.free b + (if b = j then 1 else 0) = t.free b + (if b = i then 1 else 0)

/-- Only local restrictions on consecutive projections. -/
structure Slide (p t : Frame V E) : Prop where
  bound : G.Bound t
  stable : ∀ e, ¬ G.OpenAt A p e → ¬ G.OpenAt A t e → p.h e = t.h e
  opening : ∀ e, G.Closed A p → G.OpenAt A t e → G.Available p.h (G.port e (p.h e))
  closing : ∀ e, G.OpenAt A p e → G.Closed A t → G.Available t.h (G.port e (t.h e))
  transfer : ∃ i j, Transfer p t i j ∧ (G.Closed A p → G.Closed A t →
    G.owner p.h i = G.owner p.h j ∨ G.Ordinary p.h (G.owner p.h i) (G.owner p.h j))

structure Encodes (s : State V E) (p : Frame V E) : Prop where
  valid : G.Available s.h s.v
  heads : p.h = s.h
  agent : p.free (inl s.v) = A + s.q
  rest : ∀ x, x ≠ s.v → p.free (inl x) = 0
  full : ∀ e, p.free (inr e) = G.gap s.h e

variable {G A} {p t : Frame V E}

theorem Transfer.sum_eq {i j} (u : Transfer p t i j) (S : Finset (V ⊕ E))
    (same : i ∈ S ↔ j ∈ S) : ∑ b ∈ S, p.free b = ∑ b ∈ S, t.free b := by
  classical
  have h := sum_congr (s₁ := S) rfl (fun b _ => u b)
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq'] at h
  simpa only [same, Nat.add_right_cancel_iff] using h

theorem Slide.close (d : G.Slide A p t) (b : V ⊕ E) :
    p.free b ≤ t.free b + 1 ∧ t.free b ≤ p.free b + 1 := by
  obtain ⟨i,j,u,_⟩ := d.transfer
  have := u b
  split_ifs at this <;> omega

theorem Encodes.closed {s} (a : G.Encodes A s p) : G.Closed A p := by
  intro e
  unfold OpenAt
  rw [a.full]
  have := G.gap_add s.h e
  have := G.positive e (s.h e)
  omega

variable [Fintype V] [Fintype E]
theorem Encodes.sum {s} (a : G.Encodes A s p) :
    ∑ b, p.free b = A + G.total s := by
  rw [Fintype.sum_sum_type, sum_eq_single_of_mem s.v (mem_univ _)
    (fun x _ ne => a.rest x ne), a.agent]
  simp only [a.full, total, Nat.add_assoc]

theorem inside {C : ℕ} (small : C < A) (tot : ∑ b, p.free b = A + C)
    (S : Finset (V ⊕ E)) (big : A ≤ ∑ b ∈ S, p.free b)
    (b : V ⊕ E) (big' : A ≤ p.free b) : b ∈ S := by
  classical
  by_contra hn
  have le : ∑ x ∈ insert b S, p.free x ≤ ∑ x, p.free x :=
    sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  rw [sum_insert hn] at le
  omega

theorem unique_open {C : ℕ} (small : C < A) (tot : ∑ b, p.free b = A + C)
    {e} (op : G.OpenAt A p e) (f : E) (large : A ≤ p.free (inr f)) : f = e := by
  have u := inside small tot {inr e} (by rw [sum_singleton]; unfold OpenAt at op; omega)
    (inr f) large
  simpa using u

theorem pay_of_open {C : ℕ} {e : E} (tot : ∑ b, p.free b = A + C)
    (op : G.OpenAt A p e) (bd : G.Bound p) (s : State V E)
    (eq : G.total s = C) (a : AgreesOff e s.h p.h) :
    G.cost e (s.h e) ≤ s.q := by
  classical
  rw [G.payment, eq]
  have le : ∑ f ∈ univ.erase e, G.gap s.h f ≤ ∑ f ∈ univ.erase e, p.free (inr f) := by
    apply sum_le_sum
    intro f hf
    have := bd f
    unfold gap at *
    rw [a f (mem_erase.mp hf).1]
    exact this
  rw [Fintype.sum_sum_type] at tot
  have := sum_erase_add univ (fun f => p.free (inr f)) (mem_univ e)
  unfold OpenAt at op
  omega

open scoped Classical in
noncomputable def region (G : Board V E) (h : E → Bool) (x : V) : Finset (V ⊕ E) :=
  univ.filter fun i => ReflTransGen (G.Ordinary h) x (G.owner h i)

theorem mem_region {h : E → Bool} {x : V} {i} :
    i ∈ G.region h x ↔ ReflTransGen (G.Ordinary h) x (G.owner h i) := by
  classical
  simp [region]

def Located (G : Board V E) (A : ℕ) (s : State V E) (p : Frame V E) :=
  ∃ x q, G.Walk s ⟨p.h,x,q⟩ ∧ A ≤ ∑ b ∈ G.region p.h x, p.free b

theorem Located.reach {s} (loc : G.Located A s p) (small : G.total s < A)
    (tot : ∑ b, p.free b = A + G.total s) (i : V ⊕ E) (large : A ≤ p.free i) :
    ∃ q, G.Walk s ⟨p.h,G.owner p.h i,q⟩ := by
  obtain ⟨x,q,w,big⟩ := loc
  exact ⟨q,w.trans (G.ordinary_walk q (mem_region.mp (inside small tot _ big i large)))⟩

theorem located_of_walk {s x q} (w : G.Walk s ⟨p.h,x,q⟩) (i : V ⊕ E)
    (hx : G.owner p.h i = x) (large : A ≤ p.free i) : G.Located A s p := by
  refine ⟨x,q,w,large.trans (single_le_sum (f := p.free) (fun _ _ => Nat.zero_le _) ?_)⟩
  rw [mem_region,hx]

theorem Located.next {s} (loc : G.Located A s p) (d : G.Slide A p t)
    (c : G.Closed A p) (c' : G.Closed A t) : G.Located A s t := by
  obtain ⟨i,j,u,locality⟩ := d.transfer
  obtain ⟨x,q,w,big⟩ := loc
  have hh : p.h = t.h := funext fun e => d.stable e (c e) (c' e)
  have he : i ∈ G.region p.h x ↔ j ∈ G.region p.h x := by
    rw [mem_region, mem_region]
    rcases locality c c' with h|h
    · rw [h]
    · exact ⟨fun r => r.tail h,fun r => r.tail ⟨h.2.1,h.1,G.symm h.2.2⟩⟩
  rw [u.sum_eq _ he] at big
  unfold Located
  rw [← hh]
  exact ⟨x,q,w,big⟩

/-- In a separating interval remember the last reachable departure port. -/
def Pending (G : Board V E) (s : State V E) (p : Frame V E) (e : E) :=
  ∃ h q, G.Walk s ⟨h,G.port e (h e),q⟩ ∧ AgreesOff e h p.h ∧
    G.Available h (G.port e (h e)) ∧ G.cost e (h e) ≤ q

def Track (G : Board V E) (A : ℕ) (s : State V E) (p : Frame V E) :=
  ∑ b, p.free b = A + G.total s ∧
  (G.Closed A p → G.Located A s p) ∧
  (∀ e, G.OpenAt A p e → G.Pending s p e)

variable {s : State V E}

theorem Slide.off {e} (d : G.Slide A p t) (small : G.total s < A)
    (tot : ∑ b, p.free b = A + G.total s) (large : A ≤ p.free (inr e)) :
    AgreesOff e p.h t.h := by
  intro f ne
  have one : ∀ i, A ≤ p.free (inr i) → i = e := by
    intro i big
    have := inside small tot {inr e} (by rwa [sum_singleton]) (inr i) big
    simpa using this
  have := G.positive f true
  have := d.close (inr f)
  have := mt (one f) ne
  apply d.stable <;> unfold OpenAt peak <;> omega

theorem Track.next (run : G.Track A s p) (small : G.total s < A)
    (d : G.Slide A p t) : G.Track A s t := by
  classical
  obtain ⟨tot,loc,wait⟩ := run
  have tot' : ∑ b, t.free b = A + G.total s := by
    obtain ⟨i,j,u,_⟩ := d.transfer
    rw [← u.sum_eq univ (by simp),tot]
  refine ⟨tot',?_,?_⟩
  · intro ct
    by_cases cp : G.Closed A p
    · exact (loc cp).next d cp ct
    unfold Closed at cp
    simp only [not_forall, not_not] at cp
    obtain ⟨e,op⟩ := cp
    obtain ⟨h,q,w,agr,av,pay⟩ := wait e op
    have av' := d.closing e op ct
    have big : A ≤ p.free (inr e) := by unfold OpenAt at op; omega
    have big' : A ≤ t.free (inr e) := by
      have := d.close (inr e)
      have := G.positive e true
      unfold OpenAt peak at op
      omega
    have off : AgreesOff e h t.h :=
      fun f ne => (agr f ne).trans (d.off small tot big f ne)
    by_cases eq : h e = t.h e
    · have he : h = t.h := funext fun f => by
        by_cases hf : f = e
        · rwa [hf]
        · exact off f hf
      subst h
      exact located_of_walk w (inr e) rfl big'
    · let r := q - G.cost e (h e) + G.cost e (t.h e)
      exact located_of_walk (q := r) (w.tail (.turn e off eq av av' pay
        (by dsimp [r]; omega))) (inr e) rfl big'
  · intro e op
    have big : A ≤ p.free (inr e) := by
      have := d.close (inr e)
      have := G.positive e true
      unfold OpenAt peak at op
      omega
    have off := d.off small tot big
    by_cases prev : G.OpenAt A p e
    · obtain ⟨h,q,w,a,av,pay⟩ := wait e prev
      exact ⟨h,q,w,fun f n => (a f n).trans (off f n),av,pay⟩
    have cp : G.Closed A p := by
      intro f opened
      exact prev ((unique_open small tot opened e big).symm ▸ opened)
    obtain ⟨q,w⟩ := (loc cp).reach small tot (inr e) big
    exact ⟨p.h,q,w,off,d.opening e cp op,
      pay_of_open tot' op d.bound _ (G.conservation w).symm off⟩

/-- Lemma 9 at the level of projected slides. No partition of the sequence
into intervals is required as input. -/
theorem recover {z : State V E} (start : G.Encodes A s p) (finish : G.Encodes A z t)
    (small : G.total s < A) (path : ReflTransGen (G.Slide A) p t) : G.Walk s z := by
  have inv : G.Track A s t := by
    clear finish
    induction path with
    | refl =>
      refine ⟨start.sum,fun _ => ?_,fun e op => (start.closed e op).elim⟩
      have w : G.Walk s ⟨p.h,s.v,s.q⟩ := by rw [start.heads]
      exact located_of_walk w (inl s.v) rfl (by rw [start.agent]; omega)
    | tail _ d ih => exact ih.next small d
  have r := (inv.2.1 finish.closed).reach small inv.1 (inl z.v) (by rw [finish.agent]; omega)
  obtain ⟨q,w⟩ := r
  rw [finish.heads, owner] at w
  have eq := G.conservation w
  have eq' := Nat.add_left_cancel (finish.sum.symm.trans inv.1)
  have he := eq'.trans eq
  simp only [total,Nat.add_right_cancel_iff] at he
  rw [← he] at w
  exact w

end Board
end Mobile
