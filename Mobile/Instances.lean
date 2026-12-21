module
public import Mobile.Routines
public import Mobile.Glue
public import Mobile.Decomposition

/-! # Instance-level reduction with a separate negative instance -/
@[expose] public section
noncomputable section
namespace Mobile

structure Sliding where
  U : Type
  finite : Fintype U
  graph : Graph U
  start : graph.Placement
  finish : graph.Placement
  equal : ∑ i, start.occ i = ∑ i, finish.occ i

attribute [instance] Sliding.finite

def Sliding.yes (T : Sliding) := T.graph.Reach T.start T.finish
def Sliding.outer (T : Sliding) := Nonempty (Drawing T.graph.edge)
def Sliding.narrow (T : Sliding) := Nonempty (Width.Decomposition T.graph.edge 5)

namespace Sliding

def pair : Graph Bool where
  edge _ _ := False
  symm := id
  loopless _ := id

def atSide (b : Bool) : pair.Placement :=
  ⟨fun i => if i = b then 1 else 0, by intro; split <;> decide, by intros; contradiction⟩

def negative : Sliding := ⟨Bool,inferInstance,pair,atSide false,atSide true,by
  simp [atSide]⟩

theorem no : ¬ negative.yes := by
  suffices ∀ t, pair.Reach (atSide false) t → t = atSide false by
    intro w
    have := congrArg (fun t : pair.Placement => t.occ false) (this _ w)
    simp [negative,atSide] at this
  intro t w
  cases w with
  | refl => rfl
  | tail _ h => obtain ⟨_,_,a,_⟩ := h; contradiction

theorem negative_outer : negative.outer := by
  change Nonempty (Drawing pair.edge)
  exact ⟨fun b => toLex ((if b then 1 else 0),0),
    by intro a b; cases a <;> cases b <;> simp,by intros; contradiction⟩

end Sliding

namespace Board
open Build
variable {W E : Type} [Fintype W] [Fintype E] (G : Board W E)
    (ne : ∀ e, G.port e false ≠ G.port e true)
    (s t : State W E) (hs : G.Available s.h s.v) (ht : G.Available t.h t.v)

def reduce (ne : ∀ e, G.port e false ≠ G.port e true)
    (s t : State W E) (hs : G.Available s.h s.v) (ht : G.Available t.h t.v) : Sliding :=
  if eq : G.total s = G.total t then
    ⟨_,inferInstance,target G (G.total s),image G (G.total s) s,image G (G.total s) t,
      equal_size G _ ne ⟨rfl,hs⟩ ⟨eq.symm,ht⟩⟩
  else Sliding.negative

theorem reduce_correct :
    G.Walk s t ↔ (G.reduce ne s t hs ht).yes := by
  unfold reduce
  split
  next eq => exact simulation G _ ne ⟨rfl,hs⟩ ⟨eq.symm,ht⟩
  next diff => exact ⟨fun w => (diff (G.conservation w)).elim,fun w => (Sliding.no w).elim⟩

theorem reduce_outer (d : Spine G) : (G.reduce ne s t hs ht).outer := by
  unfold reduce
  split
  · exact ⟨drawing d _ (P_pos G _)⟩
  · exact Sliding.negative_outer

end Board
end Mobile
