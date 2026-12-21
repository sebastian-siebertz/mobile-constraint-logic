module
public import Mobile.SmallOuter
public import Mobile.CompileMCL

/-! # The two restricted MCL instance families -/
@[expose] public section
noncomputable section
namespace Mobile
open Board Physical Words

namespace Board
variable {W E : Type} (G : Board W E)

/-- Simplicity on ordinary edges and separation of the two edge types.
Uniqueness for weighted edges follows from the boundary certificates. -/
def Separate := ∀ x y, G.adj x y → x ≠ y ∧ ¬ G.WeightedAdj x y

def BandwidthSix := ∃ n : ℕ, ∃ f : W ≃ Fin n,
  ∀ x y, G.underlying x y → (f x).val ≤ (f y).val + 6

end Board

namespace Physical
theorem different {x y : Pair} (h : Link x y) : x.1 ≠ y.1 := by
  cases h <;> simp <;> omega

theorem separate {S : Score.Program} {D : ℤ} (d : Large S D) : (board S D d).Separate := by
  intro x y h
  have n : x.val.1 ≠ y.val.1 := h.elim different (fun r => (different r).symm)
  exact ⟨fun eq => n (by rw [eq]),fun a => n ((Geometry.weighted d _ _).mp a).1⟩
end Physical

theorem Pendant.separate {W E : Type} {G : Board W E} (s : G.Separate)
    (x : W) (Q : Bool → ℕ) (h : ∀ i, 2 ≤ Q i) : (Pendant.board G x Q h).Separate := by
  intro u v m
  cases m with
  | plain m =>
    refine ⟨fun eq => (s _ _ m).1 (Sum.inl.inj eq),?_⟩
    rintro ⟨e|i,b,a,c⟩
    · exact (s _ _ m).2 ⟨e,b,Sum.inl.inj a,Sum.inl.inj c⟩
    · contradiction
  | out i | back i =>
    refine ⟨by simp,?_⟩
    rintro ⟨e|j,b,a,c⟩ <;> contradiction

theorem Stretch.separate {W E : Type} {G : Board W E} (s : G.Separate)
    (ok : Stretch.Proper G) : (Stretch.stretch G).Separate := by
  rintro _ _ ⟨x,y,rfl,rfl,m⟩
  refine ⟨fun eq => (s _ _ m).1 (Sum.inl.inj eq),?_⟩
  rintro ⟨f,b,h,k⟩
  exact (s _ _ m).2 ⟨f.val.1,b,(Stretch.trace_port ok h).2,(Stretch.trace_port ok k).2⟩

namespace Input
open Compile
variable {H : Digraph} {q : ℕ} [DecidableRel H] (i : Input H q) (hq : 0 < q)

theorem restrictions :
    let G := i.G hq
    G.Separate ∧ Nonempty G.Spine ∧ Nonempty G.PathForest ∧ G.BandwidthSix ∧
    (∀ x y u v, G.underlying x y → G.underlying u v →
      ¬ (Geometry.rank x < Geometry.rank u ∧ Geometry.rank u < Geometry.rank y ∧
         Geometry.rank y < Geometry.rank v)) := by
  have d := big H q i.n hq
  exact ⟨separate d,⟨Geometry.spine d⟩,⟨Geometry.weightedPaths d⟩,
    ⟨_,Geometry.order i.program,fun _ _ => Geometry.bandwidth_six d⟩,
    fun _ _ _ _ => Geometry.outerplane d⟩

theorem unit_restrictions :
    let G := i.unitBoard hq
    G.Separate ∧ Nonempty (Boundary G) ∧ Nonempty (Width.Decomposition G.underlying 4) ∧
    (∀ f, (G.cost f false = 2 ∧ G.cost f true = 1) ∨ (G.cost f false = 1 ∧ G.cost f true = 2)) ∧
    (∀ j, G.Available (i.leaf hq j).h (i.leaf hq j).v ∧ (i.leaf hq j).q = 1) :=
  ⟨Stretch.separate (Pendant.separate (i.restrictions hq).1 _ _ _) (i.proper hq),
    ⟨SmallStrip.outer _ _ _⟩,i.unit_width hq,i.unit_cost hq,
    fun j => ⟨(i.leaf_admissible hq j).2,i.leaf_cash hq j⟩⟩

end Input
end Mobile
