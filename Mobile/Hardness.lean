module
public import Mobile.Restrictions
public import Mobile.Treewidth
public import Mobile.Memory

/-! # Hardness transfer for the three target classes

The external input is the fixed-digraph H-word hardness theorem. Keep
the first algorithm and its running time explicit. Compose it with each
of the three concrete generators, including the cost of the first stage.
The predicate certifying the external algorithm passes through unchanged.
-/
@[expose] public section
noncomputable section
namespace Mobile
open Words

namespace Time

theorem Poly.mono {d f} (p : Poly d f) {i j : ℕ} (a : i ≤ j) : f i ≤ f j := by
  induction p with
  | const => exact le_rfl
  | var => exact a
  | add _ _ u v => exact Nat.add_le_add u v
  | mul _ _ u v => exact Nat.mul_le_mul u v

theorem Poly.compose {a b f g} (p : Poly a f) (q : Poly b g) :
    ∃ c, Poly c (fun n => f (g n)) := by
  induction p with
  | const k => exact ⟨_,.const k⟩
  | var => exact ⟨_,q⟩
  | add _ _ u v =>
    obtain ⟨_,i⟩ := u
    obtain ⟨_,j⟩ := v
    exact ⟨_,.add i j⟩
  | mul _ _ u v =>
    obtain ⟨_,i⟩ := u
    obtain ⟨_,j⟩ := v
    exact ⟨_,.mul i j⟩

end Time

namespace Complexity
open Time
abbrev StringBits := List Bool
abbrev Language := StringBits → Prop
def Polynomial (work : StringBits → ℕ) :=
  ∃ (d : ℕ) (p : ℕ → ℕ), Poly d p ∧ ∀ x, work x ≤ p x.length

variable {H : Digraph} {q : ℕ}

/-- An externally supplied first stage. Its polynomial covers the work
and the length of one output word. -/
structure FirstStage (H : Digraph) (q : ℕ) where
  words : StringBits → Input H q
  ticks : StringBits → ℕ
  cost : Polynomial (fun x => ticks x + (words x).n)

variable (R : FirstStage H q)

theorem FirstStage.chain {d f} (hf : Poly d f) (work : Input H q → ℕ)
    (bound : ∀ i, work i ≤ f i.n) :
    Polynomial (fun x => R.ticks x + work (R.words x)) := by
  obtain ⟨a,p,hp,b⟩ := R.cost
  obtain ⟨c,hc⟩ := hf.compose hp
  refine ⟨_,_,hp.add hc,?_⟩
  intro x
  have : R.ticks x + (R.words x).n ≤ p x.length := b x
  exact Nat.add_le_add (by omega) ((bound _).trans (hf.mono (by omega)))

variable [DecidableRel H] (hq : 0 < q)

/-- Composed time bounds for unary MCL, MCL with costs one and two, and
token sliding, respectively. -/
theorem times :
    Polynomial (fun x => R.ticks x + (R.words x).originalWork hq) ∧
    Polynomial (fun x => R.ticks x + (R.words x).binaryWork hq) ∧
    Polynomial (fun x => R.ticks x + ((R.words x).run hq).2) :=
  ⟨R.chain (board_degrees q).1 _ (fun i => i.original_bound hq),
    R.chain (board_degrees q).2 _ (fun i => i.binary_bound hq),
    R.chain (degree q) _ (fun i => i.run_bound hq)⟩

def Targets (L : Language) (x : StringBits) (i : Input H q) (hq : 0 < q) :=
  let G := i.G hq
  let B := i.unitBoard hq
  let T := i.output hq
  ((L x ↔ G.Walk (i.endpoint i.u) (i.endpoint i.v)) ∧ G.Separate ∧
    G.BandwidthSix ∧ Nonempty G.Spine ∧ Nonempty G.PathForest ∧
    (∀ w, G.Admissible (i.C hq) (i.endpoint w))) ∧
  ((L x ↔ B.Walk (i.leaf hq false) (i.leaf hq true)) ∧ B.Separate ∧
    Nonempty (Boundary B) ∧ Nonempty (Width.Decomposition B.underlying 4) ∧
    (∀ f, (B.cost f false = 2 ∧ B.cost f true = 1) ∨ (B.cost f false = 1 ∧ B.cost f true = 2)) ∧
    (∀ j, B.Available (i.leaf hq j).h (i.leaf hq j).v ∧ (i.leaf hq j).q = 1)) ∧
  ((L x ↔ T.yes) ∧ T.outer ∧ T.narrow ∧ T.graph.TreewidthLE 2)

theorem targets {L : Language} (correct : ∀ x, L x ↔ (R.words x).yes)
    (x : StringBits) : Targets L x (R.words x) hq := by
  let i := R.words x
  obtain ⟨sep,sp,paths,bw,_⟩ := i.restrictions hq
  obtain ⟨draw⟩ := i.outer hq
  exact ⟨⟨(correct x).trans (i.word_iff_board hq),sep,bw,sp,paths,i.admissible hq⟩,
    ⟨(correct x).trans (i.word_iff_unit hq),i.unit_restrictions hq⟩,
    ⟨(correct x).trans (i.word_iff_slides hq),i.outer hq,i.narrow hq,draw.treewidth_two⟩⟩

/-- Apply Wrochna's theorem in its many-one form. The parameters allow
the external theorem to use its own formal machine model for PSPACE and
its own certificate for computing the first-stage map. -/
theorem transfer (PSPACE : Language → Prop) (certified : FirstStage H q → Prop)
    (wrochna : ∀ L, PSPACE L → ∃ A, certified A ∧ ∀ x, L x ↔ (A.words x).yes) :
    ∀ L, PSPACE L → ∃ A, certified A ∧
      Polynomial (fun x => A.ticks x + (A.words x).originalWork hq) ∧
      Polynomial (fun x => A.ticks x + (A.words x).binaryWork hq) ∧
      Polynomial (fun x => A.ticks x + ((A.words x).run hq).2) ∧
      ∀ x, Targets L x (A.words x) hq := by
  intro L h
  obtain ⟨A,cert,corr⟩ := wrochna L h
  obtain ⟨a,b,c⟩ := times A hq
  exact ⟨A,cert,a,b,c,targets A hq corr⟩

end Complexity
end Mobile
