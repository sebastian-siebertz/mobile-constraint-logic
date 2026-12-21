module
public import Mobile.Width
public import Mathlib.Data.Fintype.Prod

/-! # Finite path decompositions

Index the bags by a finite total preorder. Tied indices give identical bags
by convexity. The size bound uses an injection into the available slots.
-/
@[expose] public section
namespace Mobile.Width
open Local R

variable {W : Type}

structure Decomposition (edge : W → W → Prop) (width : Nat) where
  I : Type
  finite : Fintype I
  le : I → I → Prop
  total : ∀ a b, le a b ∨ le b a
  trans : ∀ a b c, le a b → le b c → le a c
  bags : I → W → Prop
  vertices : ∀ x, ∃ i, bags i x
  edges : ∀ x y, edge x y → ∃ i, bags i x ∧ bags i y
  interval : ∀ i j k x, le i j → le j k → bags i x → bags k x → bags j x
  size : ∀ i, ∃ f : {x // bags i x} → Fin (width+1), Function.Injective f

def StripEdge (D : Int) (u v : Node) :=
  ∃ n l m, Link D l m ∧ rename n l = u ∧ rename n m = v

def Allowed (D : Int) : Local → Prop
  | base _ => True
  | leaf _ i => (i:Int) < D
  | lock _ p => internal D p

theorem occurs {D : Int} (d : 8 ≤ D) {l} (a : Allowed D l) : ∃ t, present D t l := by
  cases l with
  | base r =>
    cases r with
    | next => exact ⟨43*D+3,by simp [present,active]⟩
    | prev => exact ⟨0,by simp [present,active]; omega⟩
    | keep => exact ⟨0,trivial⟩
    | r0 => exact ⟨6*D,by simp [present,active]; omega⟩
    | _ => exact ⟨28*D,by simp [present,active]; omega⟩
  | leaf k i => exact ⟨start D k + i,a,by omega,by omega⟩
  | lock j p =>
    refine ⟨tick D (first D p) j,a,?_⟩
    have e : clock D (tick D (first D p) j) j = first D p := by
      cases j <;> simp [clock,tick]
    rw [e]
    exact lock_vertex d (.inl a)

theorem pathwidth_five [Fintype W] {D : Int} (d : 8 ≤ D)
    (edge : W → W → Prop) (label : W → Node) (inj : Function.Injective label)
    (vertices : ∀ x, ∃ n l, Allowed D l ∧ rename n l = label x)
    (edges : ∀ x y, edge x y →
      StripEdge D (label x) (label y) ∨ StripEdge D (label y) (label x)) :
    Nonempty (Decomposition edge 5) := by
  classical
  have pair (p : W × W) : ∃ t : Int × Int,
      bag D t.1 t.2 (label p.1) ∧ (edge p.1 p.2 → bag D t.1 t.2 (label p.2)) := by
    by_cases h : edge p.1 p.2
    · rcases edges _ _ h with ⟨n,l,m,e,hl,hm⟩|⟨n,l,m,e,hl,hm⟩
      · obtain ⟨t,a,b⟩ := covered d e n
        exact ⟨(n,t),hl ▸ a,fun _ => hm ▸ b⟩
      · obtain ⟨t,a,b⟩ := covered d e n
        exact ⟨(n,t),hm ▸ b,fun _ => hl ▸ a⟩
    · obtain ⟨n,l,a,b⟩ := vertices p.1
      obtain ⟨t,r⟩ := occurs d a
      exact ⟨(n,t),⟨l,b,r⟩,fun e => (h e).elim⟩
  let T (p : W × W) := Classical.choose (pair p)
  have spec (p : W × W) : bag D (T p).1 (T p).2 (label p.1) ∧
      (edge p.1 p.2 → bag D (T p).1 (T p).2 (label p.2)) := Classical.choose_spec (pair p)
  refine ⟨⟨W × W,inferInstance,fun a b => before (T a).1 (T a).2 (T b).1 (T b).2,
    ?_,?_,fun a x => bag D (T a).1 (T a).2 (label x),
    fun x => ⟨(x,x),(spec (x,x)).1⟩,
    fun x y h => ⟨(x,y),(spec (x,y)).1,(spec (x,y)).2 h⟩,
    fun _ _ _ _ ij jk a b => contiguous a b ij jk,?_⟩⟩
  · intro a b; unfold before; omega
  · intro a b c; unfold before; omega
  · intro i
    obtain ⟨f,h⟩ := six_slots d (T i).1 (T i).2
    refine ⟨fun x => f ⟨label x.val,x.property⟩,?_⟩
    intro x y he
    exact Subtype.ext (inj (congrArg Subtype.val (h _ _ he)))

end Mobile.Width
