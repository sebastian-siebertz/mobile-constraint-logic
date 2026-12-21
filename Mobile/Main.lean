module
public import Mobile.Instances
public import Mobile.BoardGeometry
public import Mobile.BoardTotal
public import Mobile.CompileSize

/-! # From valid words to independent sets on outerplane graphs

All objects in the reduction are fixed by the two input words and their
alphabet. No encoding, simulation or embedding is an input to the theorem.
-/
@[expose] public section
noncomputable section
namespace Mobile
open Words

structure Input (H : Digraph) (q : ℕ) where
  u : Word
  v : Word
  source : Valid q H none u
  target : Valid q H none v
  length : v.length = u.length

namespace Input
open Compile Physical Board.Build
variable {H : Digraph} {q : ℕ} [DecidableRel H] (i : Input H q) (hq : 0 < q)

def yes := Relation.ReflTransGen (Change q H) i.u i.v
abbrev n := i.u.length
abbrev program := compiled H q i.n
abbrev G := Compile.graph H q i.n hq
abbrev endpoint (w : Word) : Configuration H q i.n :=
  init i.program (budget q i.n) (initialBits (code H q i.n) w)
abbrev C := (i.G hq).total (i.endpoint i.u)

theorem word_iff_board : i.yes ↔ (i.G hq).Walk (i.endpoint i.u) (i.endpoint i.v) :=
  word_board (big H q i.n hq) (fun _ => trivial) (off H q i.n) (code H q i.n) hq
    i.u i.v i.source i.target rfl i.length

theorem admissible (w : Word) : (i.G hq).Admissible (i.C hq) (i.endpoint w) :=
  ⟨init_total (big H q i.n hq) _ _, init_available (big H q i.n hq) _⟩

theorem ends (e : E i.program) : (i.G hq).port e false ≠ (i.G hq).port e true := by
  intro eq
  have t := congrArg (fun x : V i.program => x.val.2) eq
  change e.val.2 = e.val.2 + 1 at t
  omega

def output : Sliding :=
  ⟨_,inferInstance,Board.Build.target (i.G hq) (i.C hq),
    image (i.G hq) (i.C hq) (i.endpoint i.u),image (i.G hq) (i.C hq) (i.endpoint i.v),
    equal_size _ _ (i.ends hq) (i.admissible hq i.u) (i.admissible hq i.v)⟩

theorem word_iff_slides : i.yes ↔ (i.output hq).yes :=
  (i.word_iff_board hq).trans
    (simulation _ _ (i.ends hq) (i.admissible hq i.u) (i.admissible hq i.v))

theorem outer : (i.output hq).outer :=
  ⟨drawing (Geometry.spine (big H q i.n hq)) _ (P_pos (i.G hq) (i.C hq))⟩

theorem narrow : (i.output hq).narrow :=
  Strip.width (big H q i.n hq) _ (P_pos (i.G hq) (i.C hq))

include hq in
theorem cash_bound (w : Word) : (i.endpoint w).q ≤ cashCap q i.n := by
  have large := big H q i.n hq
  have h := init_cash large (initialBits (code H q i.n) w)
  have := init_q large (initialBits (code H q i.n) w)
  have := penalty_cast q i.n
  unfold endpoint program cashCap
  omega

theorem size : Fintype.card (i.output hq).U ≤ vertexCap q i.n :=
  output_size H q i.n hq _ (i.cash_bound hq i.u)

theorem reduction :
    (i.yes ↔ (i.output hq).yes) ∧ (i.output hq).outer ∧ (i.output hq).narrow ∧
    Fintype.card (i.output hq).U ≤ vertexCap q i.n :=
  ⟨i.word_iff_slides hq,i.outer hq,i.narrow hq,i.size hq⟩

end Input
end Mobile
