module
public import Mobile.CompileTime

/-! # Array implementation of the sliding list generator

Compute the two endpoint costs and the two orientations once per row
before visiting individual vertices. The proof compares the complete
lists, including their order, with the charged generator.
-/
@[expose] public section
namespace Mobile.Input
open Physical Compile Words Time

variable {H : Digraph} {q : Nat} [DecidableRel H] (i : Input H q) (hq : 0 < q)

abbrev Table (S : Score.Program) := Vector (Vector Row 6) (S.length+2)

@[noinline] def cache : Table i.program :=
  Vector.ofFn (fun x => Vector.ofFn (fun y => i.row (edgeAt i.program (x,y))))

def fetch (rows : Table i.program) (e : E i.program) : Row :=
  let k := i.address e
  (rows.get k.1).get k.2

theorem cached (e : E i.program) : i.fetch i.cache e = i.row e := by
  simp [cache,fetch,Vector.get]
  exact i.read_row e

def prices (rows : Table i.program) (e : E i.program) (b : Bool) :=
  if b then (i.fetch rows e).right else (i.fetch rows e).left

theorem price_correct : i.prices i.cache = (i.G hq).cost := by
  funext e b
  rw [prices,cached]
  cases b
  · exact (fee_spec H q i.n hq e false).1
  · exact (fee_spec H q i.n hq e true).1

def prepareWith (rows : Table i.program) (ok : rows = i.cache) :
    Board (V i.program) (E i.program) :=
  { i.G hq with cost := i.prices rows
                positive := by rw [ok,i.price_correct hq]; exact (i.G hq).positive }

abbrev prepared := i.prepareWith hq i.cache rfl

theorem prepared_eq : i.prepared hq = i.G hq := by
  unfold prepared prepareWith
  simp only [i.price_correct hq]

def initialWith (rows : Table i.program) (r : Bool) : Configuration H q i.n :=
  let w := if r then i.v else i.u
  { i.endpoint w with h := fun e => if r then (i.fetch rows e).dst else (i.fetch rows e).src }

def initial (r : Bool) := i.initialWith i.cache r

theorem initial_eq (r : Bool) :
    i.initial r = i.endpoint (if r then i.v else i.u) := by
  have hh : (fun e => if r then (i.fetch i.cache e).dst else (i.fetch i.cache e).src) =
      (i.endpoint (if r then i.v else i.u)).h := by
    funext e
    cases r
    · simp only [cached]; exact (orientation_spec H q i.n i.u e).1
    · simp only [cached]; exact (orientation_spec H q i.n i.v e).1
  simp only [initial,initialWith,hh]

@[noinline] def streams {W E : Type} [DecidableEq W] [DecidableEq E]
    (G : Board W E) [DecidableRel G.adj] (a p : ℕ) (hp : 0 < p)
    (xs : List W) (es : List E) (s t : State W E) :
    Lists (Board.Build.Node G a p) :=
  let names := Emit.vertices G a p hp xs es
  let trials := Emit.trials G a p xs es
  ⟨names,trials.filterMap (Emit.emit G a p hp),
    names.filter (fun v => Emit.markAt G a p s v = 1),
    names.filter (fun v => Emit.markAt G a p t v = 1)⟩

local instance cachedAdj : DecidableRel (i.prepared hq).adj :=
  decideAdj _ _ (big H q i.n hq)

theorem ready : 0 < i.capacity := by
  unfold capacity scale
  omega

def fast : Lists (i.output hq).U :=
  let rows := i.cache
  let printed := streams (i.prepareWith hq rows rfl) i.scale i.capacity i.ready
    (ws i.program) (es i.program) (i.initialWith rows false) (i.initialWith rows true)
  cast (by
    change Lists (Board.Build.Node (i.prepared hq) i.scale i.capacity) =
      Lists (Board.Build.Node (i.G hq) ((i.G hq).scale (i.C hq)) (Board.Build.P (i.G hq) (i.C hq)))
    rw [i.prepared_eq hq,i.scale_eq hq,i.capacity_eq hq]) printed

theorem fast_eq : i.fast hq = (i.run hq).1 := by
  rw [run_eq]
  unfold fast
  dsimp only
  rw [show i.initialWith i.cache false = i.endpoint i.u from i.initial_eq false,
    show i.initialWith i.cache true = i.endpoint i.v from i.initial_eq true]
  generalize_proofs ok he hp
  generalize cachedAdj i hq = d
  revert d hp he
  unfold prepared
  have pe : i.prepareWith hq i.cache ok = i.G hq := i.prepared_eq hq
  rw [pe,i.scale_eq hq,i.capacity_eq hq]
  intro eq hp d
  have e : d = decideAdj _ _ (big H q i.n hq) := Subsingleton.elim _ _
  subst d
  rfl

end Mobile.Input
