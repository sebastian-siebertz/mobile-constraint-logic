module
public import Mobile.CompileOutput
public import Mobile.Main

@[expose] public section

/-!
# List output and construction costs

The emitted graph and independent sets use the actual vertex type of
'Input.output'. Lists are interpreted by membership, with undirected
edge pairs and possibly repeated names.

We count visits to list cells and calls to fixed-size arithmetic,
comparison and lookup routines. A label query scans the list of
channels. An initial bit query scans the list of blocks. The alphabet
relation is an oracle. These bounds describe a unit-cost list model,
and do not model Lean evaluation, allocation or bit complexity.
-/

namespace Mobile.Input
open Compile Physical Words

variable {H : Digraph} {q : Nat} [DecidableRel H] (i : Input H q) (hq : 0 < q)

/-- A list presentation of a token-sliding instance. -/
structure Lists (α : Type) where
  nodes : List α
  edges : List (α × α)
  source : List α
  goal : List α

def emit : Lists (i.output hq).U :=
  ⟨vertexList H q i.n hq (i.C hq),edgeList H q i.n hq (i.C hq),
    tokenList H q i.n hq (i.C hq) (i.endpoint i.u),
    tokenList H q i.n hq (i.C hq) (i.endpoint i.v)⟩

theorem emit_correct (a b : (i.output hq).U) :
    a ∈ (i.emit hq).nodes ∧
    ((i.output hq).graph.edge a b ↔
      (a,b) ∈ (i.emit hq).edges ∨ (b,a) ∈ (i.emit hq).edges) ∧
    (a ∈ (i.emit hq).source ↔ (i.output hq).start.occ a = 1) ∧
    (a ∈ (i.emit hq).goal ↔ (i.output hq).finish.occ a = 1) :=
  ⟨vertexList_mem _ _ _ _ _ _,edgeList_iff _ _ _ _ _ _ _,
   tokenList_mem _ _ _ _ _ (i.admissible hq i.u) a,
   tokenList_mem _ _ _ _ _ (i.admissible hq i.v) a⟩

theorem C_bound : i.C hq ≤ conservedCap q i.n :=
  conserved_bound H q i.n hq _ (i.cash_bound hq i.u)

/-- Number of vertex names written, including both ends of each edge. -/
theorem emit_bound :
    let l := i.emit hq
    l.nodes.length + 2*l.edges.length + l.source.length + l.goal.length ≤
      3 * vertexCap q i.n + 2 * trialsCap q i.n := by
  have hc := i.C_bound hq
  apply Nat.le_trans (Nat.add_le_add
    (Nat.add_le_add
      (Nat.add_le_add (vertexList_bound H q i.n hq _ hc)
        (Nat.mul_le_mul_left 2 (edgeList_bound H q i.n hq _ hc)))
      (tokenList_bound H q i.n hq _ hc (i.endpoint i.u)))
    (tokenList_bound H q i.n hq _ hc (i.endpoint i.v)))
  omega

end Mobile.Input

namespace Mobile.Time
open Compile Physical Words

/-! ## Filling the channel table

One visit per list constructor created, including the copies in each
append. The recurrences account separately for each traversal of
'records' in 'body' and each traversal of 'block' in 'cells'. -/

variable (H : Digraph) [DecidableRel H] (q n : Nat)

def bodyWork (R : Params) (p : Option Int) (i : Int) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let d := (q:Int)-(k+1:Int)
    2 * (R.records H p i d q).length + 2 + bodyWork R p i k

def tableWork (R : Params) (p : Option Int) : Nat → Nat
  | 0 => 2
  | k+1 =>
    let i := R.N-(k+1:Int)
    2 + bodyWork H q R p i q + (R.block H p i q).length + tableWork R (some 0) k

theorem body_count (R : Params) (p : Option Int) (i : Int) (k : Nat) :
    bodyWork H q R p i k = k*(4*q+2) := by
  induction k with
  | zero => simp [bodyWork]
  | succ k ih => simp [bodyWork,ih,Params.records_len,Nat.succ_mul]; omega

theorem table_count (R : Params) (p : Option Int) (k : Nat) :
    tableWork H q R p k = k*(2+q*(4*q+2)+(2+q*(2*q+2)))+2 := by
  induction k generalizing p with
  | zero => simp [tableWork]
  | succ k ih =>
    simp only [tableWork,body_count,Params.block,List.length_cons,Params.body_len,
      Nat.succ_mul,ih]
    omega

/-! ## List probes

Both probes below return their answer and their cost. One step is
one fixed-size branch of the indicated recursion. -/

def readCell : List Cell → Nat → Cell × Nat
  | [], _ => (constant ⟨0,0,0⟩,1)
  | c::_, 0 => (c,1)
  | _::cs, j+1 => let (c,t) := readCell cs j; (c,t+1)

theorem readCell_spec (cs : List Cell) (j : Nat) :
    (readCell cs j).1 = cs[j]?.getD (constant ⟨0,0,0⟩) ∧
    (readCell cs j).2 ≤ cs.length+1 := by
  induction cs generalizing j with
  | nil => simp [readCell]
  | cons c cs ih =>
    cases j with
    | zero => simp [readCell]
    | succ j =>
      have := ih j
      simp only [readCell,List.getElem?_cons_succ,List.length_cons]
      exact ⟨this.1,Nat.succ_le_succ this.2⟩

def label (j : Int) (b : Bool) : Scan.Label × Nat :=
  let (c,t) := readCell (table H q n) (j-1).toNat
  (c.eval b,t+1)

theorem label_spec (j : Int) (b : Bool) :
    (label H q n j b).1 = (compiled H q n).table j b ∧
    (label H q n j b).2 ≤ channels q n + 2 := by
  have h := readCell_spec (table H q n) (j-1).toNat
  have eq : (table H q n).length = channels q n := compiled_length H q n
  exact ⟨congrArg (fun c : Cell => c.eval b) h.1, Nat.succ_le_succ (eq ▸ h.2)⟩

def readBit : List Layout.Bits → Int → Int → Bool × Nat
  | [], _, _ => (false,1)
  | b::bs, base, j =>
    if j < base then (false,1)
    else if j < base + width q then (bit q b (j - base),1)
    else let (v,t) := readBit bs (base + width q) j; (v,t+1)

theorem readBit_spec (bs : List Layout.Bits) (base j : Int) :
    (readBit q bs base j).1 = packFrom q bs base j ∧
    (readBit q bs base j).2 ≤ bs.length+1 := by
  induction bs generalizing base with
  | nil => simp [readBit,packFrom]
  | cons b bs ih =>
    have h := ih (base + width q)
    simp only [readBit,packFrom,List.length_cons]
    split
    · simp
    · split
      · simp
      · exact ⟨h.1,Nat.succ_le_succ h.2⟩

def initial (w : Word) (j : Int) := readBit q (Realize.write w (Realize.blank w)) 1 j

theorem initial_spec (w : Word) (j : Int) :
    (initial q w j).1 = initialBits (code H q n) w j ∧
    (initial q w j).2 ≤ w.length+1 := by
  have h := readBit_spec q (Realize.write w (Realize.blank w)) 1 j
  have eq : (Realize.write w (Realize.blank w)).length = w.length := by
    simp [Realize.write,Realize.combine,Realize.mask,Realize.blank]
  rw [eq] at h
  exact h


/-! ## Edge orientations, payments, and the two input balances -/

open Zigzag

def orientation (w : Word) (e : E (compiled H q n)) : Bool × Nat :=
  let k := e.val.1
  let r := decide (onR 0 1 (k+1))
  let (b,t) := initial q w (if r then k+1 else k-1)
  let d := if k = 1 then 0 else if k = 0 then 0 else
    if r then rdepth (some b) else ldepth (some b)
  (decide (e.val.2 < d),t+1)

theorem orientation_spec (w : Word) (e : E (compiled H q n)) :
    (orientation H q n w e).1 =
      arrows _ (start (initialBits (code H q n) w)) e ∧
    (orientation H q n w e).2 ≤ w.length+2 := by
  constructor
  · simp only [orientation,arrows,sel,Physical.start,endpoint,fill,depth,ite_true,
      (initial_spec H q n w _).1]
    by_cases h : onR 0 1 (e.val.1+1) <;> simp [h]
  · exact Nat.succ_le_succ (initial_spec H q n w _).2

def summand (w : Word) (j : Int) : Int × Nat :=
  let (b,t) := initial q w j
  let (c,u) := label H q n j b
  (if onR 0 1 j then c.r else c.l,t+u+1)

theorem summand_spec (w : Word) (j : Int) :
    (summand H q n w j).1 =
      term (compiled H q n) (budget q n) 0 1 (fill (initialBits (code H q n) w)) j ∧
    (summand H q n w j).2 ≤ w.length + channels q n + 4 := by
  simp only [summand,term,fill]
  constructor
  · rw [(label_spec H q n _ _).1,(initial_spec H q n _ _).1]
  · have := (initial_spec H q n w j).2
    have := (label_spec H q n j (initial q w j).1).2
    omega

theorem sumWork {α : Type} (l : List α) (f : α → Nat) (k : Nat) (h : ∀ a, f a ≤ k) :
    (l.map f).sum ≤ l.length*k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

def balance (w : Word) : Nat × Nat :=
  let js := Score.indices (compiled H q n).length
  let summands := js.map (summand H q n w)
  let D := budget q n
  let s := 1 + value (compiled H q n) D (0,0) + (summands.map Prod.fst).sum
  ((6*D + s + value (compiled H q n) D (1,0)).toNat,
    (summands.map Prod.snd).sum + 3*js.length + 1)

theorem balance_spec (w : Word) :
    (balance H q n w).1 =
      (init (compiled H q n) (budget q n) (initialBits (code H q n) w)).q ∧
    (balance H q n w).2 ≤ channels q n * (w.length + channels q n + 4) +
      3 * channels q n + 1 := by
  simp only [balance,List.map_map]
  constructor
  · rw [show (Prod.fst ∘ summand H q n w) =
        term (compiled H q n) (budget q n) 0 1 (fill (initialBits (code H q n) w))
        from funext (fun j => (summand_spec H q n w j).1)]
    rfl
  · apply Nat.add_le_add_right
    apply Nat.add_le_add
    · apply (sumWork _ _ _ (fun j => (summand_spec H q n w j).2)).trans
      simp [Score.indices,compiled_length]
    · simp [Score.indices,compiled_length]


/-- Three probes suffice for the offset and both cases of vertex value.
Probing unused labels has no effect on the answer. -/
def fee (e : E (compiled H q n)) (b : Bool) : Nat × Nat :=
  let a := e.val
  let x := (port (compiled H q n) e b).val
  let D := budget q n
  let (f,t) := label H q n (a.1+1) (decide (a.2 = 2))
  let (l,u) := label H q n (x.1-1) (decide (x.2 = -2))
  let (r,v) := label H q n (x.1+1) (decide (x.2 = 3))
  let δ := if a.2 = 0 ∨ a.2 = 2 then -2*D + f.f else -3*D
  let V := if x.2 = 0 then (if x.1 = 0 ∨ x.1 = (compiled H q n).scan.last then 0 else -2*D)
    else if x.2 = 2 then -2*D else if x.2 < 0 then l.l else r.r
  ((6*D + δ + V).toNat,t+u+v+1)

theorem fee_spec (hq : 0 < q) (e : E (compiled H q n)) (b : Bool) :
    (fee H q n e b).1 = (Compile.graph H q n hq).cost e b ∧
    (fee H q n e b).2 ≤ 3*channels q n + 7 := by
  let x := (port (compiled H q n) e b).val
  simp only [fee]
  constructor
  · rw [(label_spec H q n _ _).1,(label_spec H q n _ _).1,(label_spec H q n _ _).1]
    rfl
  · have := (label_spec H q n (e.val.1+1) (decide (e.val.2 = 2))).2
    have := (label_spec H q n (x.1-1) (decide (x.2 = -2))).2
    have := (label_spec H q n (x.1+1) (decide (x.2 = 3))).2
    unfold x at *
    omega

end Mobile.Time

namespace Mobile.Input
open Time Compile Physical Words Finset

variable {H : Digraph} {q : Nat} [DecidableRel H] (i : Input H q) (hq : 0 < q)

/-- Cache both fees and both initial orientations per weighted edge.
The two units cover computation of the maximum and the source gap,
and the updates of the running sum and maximum. -/
structure Row where
  left : Nat
  right : Nat
  src : Bool
  dst : Bool
  ticks : Nat

def Row.peak (r : Row) := max r.right r.left
def Row.gap (r : Row) := r.peak - if r.src then r.right else r.left

def row (e : E i.program) : Row :=
  let (l,s) := fee H q i.n e false
  let (r,t) := fee H q i.n e true
  let (b,u) := orientation H q i.n i.u e
  let (c,v) := orientation H q i.n i.v e
  ⟨l,r,b,c,s+t+u+v+2⟩

theorem row_spec (e : E i.program) :
    (i.row e).peak = (i.G hq).peak e ∧
    (i.row e).gap = (i.G hq).gap (i.endpoint i.u).h e ∧
    (i.row e).dst = (i.endpoint i.v).h e ∧
    (i.row e).ticks ≤ 6*channels q i.n + 2*i.n + 20 := by
  have l := fee_spec H q i.n hq e false
  have r := fee_spec H q i.n hq e true
  have u := orientation_spec H q i.n i.u e
  have v := orientation_spec H q i.n i.v e
  have ul : i.u.length = i.n := rfl
  have length : i.v.length = i.n := i.length
  simp only [row,Row.peak,Row.gap,l.1,r.1,u.1,v.1]
  refine ⟨rfl,?_,rfl,by omega⟩
  change _ = (i.G hq).peak e - (i.G hq).cost e (arrows _ (Physical.start _) e)
  cases arrows _ (Physical.start (initialBits (Compile.code H q i.n) i.u)) e <;> rfl

def total := (balance H q i.n i.u).1 + ∑ e, (i.row e).gap
def scale := 1 + max i.total (univ.sup fun e => (i.row e).peak)
def capacity := i.scale + i.total

theorem total_eq : i.total = i.C hq := by
  unfold total
  rw [(balance_spec H q i.n i.u).1]
  simp only [(i.row_spec hq _).2.1]
  rfl

theorem scale_eq : i.scale = (i.G hq).scale (i.C hq) := by
  simp only [scale,i.total_eq hq,(i.row_spec hq _).1]
  rfl

theorem capacity_eq : i.capacity = Board.Build.P (i.G hq) (i.C hq) := by
  rw [capacity,i.scale_eq hq,i.total_eq hq]
  rfl


/-! ## Polynomial bound for the preparation passes

Use direct addressing by rectangle coordinates for the fee and arrow
rows. Enumeration may repeat a coordinate. A seen-bit prevents adding
its contribution to the total more than once. We charge a setup pass
for each endpoint's length, code, blank, mask and zip, four rectangle
passes for addressing and initialization, and one fixed computation
of the scalar parameters. -/

def setup :=
  tableWork H q (params q i.n) none i.n +
    5*(i.u.length + i.v.length) + 4*(rectangle i.program).length + 1 +
    (balance H q i.n i.u).2 + (balance H q i.n i.v).2 +
    ∑ e, (i.row e).ticks

def balanceCap (q n : Nat) :=
  channels q n * (n + channels q n + 4) + 3*channels q n + 1

def setupCap (q n : Nat) :=
  n*(2+q*(4*q+2)+(2+q*(2*q+2)))+2 + 5*(n+n) + 4*slots q n + 1 +
    balanceCap q n + balanceCap q n + slots q n*(6*channels q n + 2*n + 20)

include hq in
theorem setup_bound : i.setup ≤ setupCap q i.n := by
  have eq : (rectangle i.program).length = slots q i.n := by
    rw [rectangle_len,program,compiled_length]; rfl
  have len : i.v.length = i.n := i.length
  have rows := Finset.sum_le_card_nsmul Finset.univ (fun e => (i.row e).ticks)
    _ (fun e _ => (i.row_spec hq e).2.2.2)
  rw [card_univ,Nat.nsmul_eq_mul] at rows
  rw [setup,table_count,eq,len]
  apply Nat.add_le_add _ (rows.trans (Nat.mul_le_mul_right _ (board_size H q i.n).2))
  apply Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (balance_spec H q i.n i.u).2)
  have := (balance_spec H q i.n i.v).2
  rw [len] at this
  exact this

end Mobile.Input


namespace Mobile.Time

/-- A charged stream. Each incoming record contributes an optional output
and a local cost. Accumulate in reverse order to keep the recursive call
in tail position even for very long lists. -/
def collect {α β : Type} (f : α → Option β × Nat) :
    List α → List β → Nat → List β × Nat
  | [], bs, t => (bs.reverse,t)
  | a::as, bs, t =>
    let (b,u) := f a
    collect f as (match b with | some b => b::bs | none => bs) (t+u)

def gather {α β : Type} (f : α → Option β × Nat) (as : List α) :=
  collect f as [] 0

theorem collect_eq {α β : Type} (f : α → Option β × Nat)
    (as : List α) (bs : List β) (t : Nat) :
    collect f as bs t =
      (bs.reverse ++ as.filterMap (fun a => (f a).1), t + (as.map (fun a => (f a).2)).sum) := by
  induction as generalizing bs t with
  | nil => simp [collect]
  | cons a as ih =>
    obtain ⟨b,u,eq⟩ : ∃ b u, f a = (b,u) := ⟨_,_,rfl⟩
    cases b <;> simp [collect,eq,ih,Nat.add_assoc]

theorem gather_eq {α β : Type} (f : α → Option β × Nat) (as : List α) :
    (gather f as).1 = as.filterMap (fun a => (f a).1) := by
  simp [gather,collect_eq]

theorem gather_cost {α β : Type} (f : α → Option β × Nat) (as : List α)
    (k : Nat) (h : ∀ a, (f a).2 ≤ k) :
    (gather f as).2 ≤ as.length*k := by
  simp only [gather,collect_eq,Nat.zero_add]
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := h a
    omega

end Mobile.Time


namespace Mobile.Input
open Time Compile Physical Words

variable {H : Digraph} {q : Nat} [DecidableRel H] (i : Input H q) (hq : 0 < q)

/-! ## Output streams

With the balances, path length and edge rows available, generating
the next candidate and testing it takes one fixed-size operation.
For a path vertex the test uses 'Emit.pathEntry'. For an interior
vertex it uses the local 'Interlock.pattern'. The vertex stream
is generated once, then read twice. The edge stream is generated
once and filtered once. The bounds include failed candidates.
-/

local instance : DecidableRel (i.G hq).adj :=
  decideAdj _ _ (big H q i.n hq)

abbrev Name := Site H q i.n hq (i.C hq)

def trials := Emit.trials (i.G hq) (shift H q i.n hq (i.C hq))
  (shift H q i.n hq (i.C hq) + i.C hq) (ws i.program) (es i.program)

/-- Close over the board, capacities and endpoint once per stream. -/
@[noinline] def edgeProbe {α β : Type} (probe : α → Option β) (t : α) := (probe t,1)

@[noinline] def tokenProbe {α : Type} (probe : α → Int) (p : α) :=
  (if probe p = 1 then some p else none,1)

def testEdge : Emit.Trial (V i.program) (E i.program) → Option (i.Name hq × i.Name hq) × Nat :=
  edgeProbe (Emit.emit (i.G hq) _ _ (pathPositive H q i.n hq (i.C hq)))

def testToken (w : Word) : i.Name hq → Option (i.Name hq) × Nat :=
  tokenProbe (Emit.markAt (i.G hq) _ _ (i.endpoint w))

def run : Lists (i.output hq).U × Nat :=
  let vs := vertexList H q i.n hq (i.C hq)
  let (edges,a) := gather (i.testEdge hq) (i.trials hq)
  let (source,b) := gather (i.testToken hq i.u) vs
  let (goal,c) := gather (i.testToken hq i.v) vs
  (⟨vs,edges,source,goal⟩,
    i.setup + vs.length + (i.trials hq).length + a + b + c)

theorem gather_token (w : Word) :
    (gather (i.testToken hq w) (vertexList H q i.n hq (i.C hq))).1 =
      tokenList H q i.n hq (i.C hq) (i.endpoint w) := by
  rw [gather_eq]
  unfold tokenList Emit.tokens vertexList
  generalize Emit.vertices _ _ _ _ _ _ = vs
  induction vs with
  | nil => rfl
  | cons a vs ih =>
    rw [List.filterMap_cons,List.filter_cons]
    simp only [testToken,tokenProbe,decide_eq_true_eq] at *
    by_cases h : Emit.markAt (i.G hq) _ _ (i.endpoint w) a = 1 <;> simp [h,ih]

theorem run_eq : (i.run hq).1 = i.emit hq := by
  simp only [run,gather_token]
  rw [gather_eq]
  rfl

/-- An explicit polynomial in n for each fixed alphabet. -/
def timeCap (q n : Nat) :=
  setupCap q n + vertexCap q n + trialsCap q n + trialsCap q n +
    vertexCap q n + vertexCap q n

theorem run_bound : (i.run hq).2 ≤ timeCap q i.n := by
  have hc := i.C_bound hq
  have v := vertexList_bound H q i.n hq _ hc
  have e : (i.trials hq).length ≤ trialsCap q i.n := trials_bound H q i.n hq _ hc
  have a := gather_cost (i.testEdge hq) (i.trials hq) 1 (fun _ => le_rfl)
  have b := gather_cost (i.testToken hq i.u) (vertexList H q i.n hq (i.C hq)) 1
    (fun _ => le_rfl)
  have c := gather_cost (i.testToken hq i.v) (vertexList H q i.n hq (i.C hq)) 1
    (fun _ => le_rfl)
  rw [Nat.mul_one] at a b c
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (i.setup_bound hq) v) e)
    (a.trans e)) (b.trans v)) (c.trans v)

end Mobile.Input


namespace Mobile.Time
open Compile Input

/-- A syntactic degree certificate, with nonnegative integer coefficients. -/
inductive Poly : Nat → (Nat → Nat) → Prop where
  | const (a : Nat) : Poly 0 (fun _ => a)
  | var : Poly 1 (fun n => n)
  | add {d e : Nat} {f g : Nat → Nat} : Poly d f → Poly e g →
      Poly (max d e) (fun n => f n + g n)
  | mul {d e : Nat} {f g : Nat → Nat} : Poly d f → Poly e g →
      Poly (d+e) (fun n => f n * g n)

theorem Poly.bound {d : Nat} {f : Nat → Nat} (h : Poly d f) (n : Nat) :
    f n ≤ f 1 * (n+1)^d := by
  induction h with
  | const => simp
  | var => simp
  | @add d e f g _ _ hf hg =>
    rw [Nat.add_mul]
    exact Nat.add_le_add
      (hf.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left d e))))
      (hg.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right d e))))
  | @mul d e f g _ _ hf hg =>
    rw [Nat.pow_add,Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul hf hg

open Poly

/-- Degree five in word length, including table setup and both placements. -/
theorem degree (q : Nat) : Poly 5 (timeCap q) := by
  have m : Poly 1 (channels q) :=
    mul (const 2) (add (mul var (const (q*(q+1)+1))) (const 1))
  have a : Poly 2 (amplitude q) :=
    add (const (3*q+1)) (mul (add var (const 1))
      (add (mul (const (6*q)) (add m (const 1))) (const (3*q))))
  have d : Poly 3 (penalty q) := add (const 2) (mul (add m (const 1)) a)
  have s : Poly 1 (slots q) := mul (add m (const 2)) (const 6)
  have k : Poly 3 (priceCap q) := mul (const 6) d
  have c : Poly 4 (conservedCap q) := add (mul (const 8) d) (mul s k)
  have o : Poly 4 (offsetCap q) := add (add (const 1) c) k
  have p : Poly 4 (pathCap q) := add o c
  have v : Poly 5 (vertexCap q) :=
    add (mul s (mul (const 2) p))
      (mul s (add (mul (const 18) (add o k)) (const 5)))
  have e : Poly 5 (trialsCap q) :=
    add (add (mul s (mul (const 2) p)) (mul s s))
      (mul s (add (const 9) (mul (const 36) (add o k))))
  have b : Poly 2 (balanceCap q) :=
    add (add (mul m (add (add var m) (const 4))) (mul (const 3) m)) (const 1)
  have t : Poly 2 (setupCap q) :=
    add (add (add (add (add (add
      (add (mul var (const (2+q*(4*q+2)+(2+q*(2*q+2))))) (const 2))
      (mul (const 5) (add var var))) (mul (const 4) s)) (const 1)) b) b)
      (mul s (add (add (mul (const 6) m) (mul (const 2) var)) (const 20)))
  exact add (add (add (add (add t v) e) e) v) v

end Mobile.Time


namespace Mobile.Input
open Compile Physical Words

variable {H : Digraph} {q : Nat} [DecidableRel H] (i : Input H q) (hq : 0 < q)

/-- The edge rows can use the same direct addresses as the rectangle.
Unused coordinates need no special sentinel value. -/
def address (e : E i.program) : Rectangle i.program := by
  let u := e.val
  have h := e.property.1
  unfold Physical.Allowed Score.Program.scan at h
  simp only at h
  exact (⟨u.1.toNat,by dsimp [u]; omega⟩,⟨(u.2+2).toNat,by dsimp [u]; omega⟩)

theorem read_row (e : E i.program) :
    i.row (edgeAt i.program (i.address e)) = i.row e := by
  have h := e.property.1
  unfold Physical.Allowed Score.Program.scan at h
  simp only at h
  have p : position i.program (i.address e) = e.val := by
    apply Prod.ext <;> simp only [position,address] <;> omega
  simp [edgeAt,p,e.property]

/-- End-to-end result for the list presentation, in the unit-cost
model of this module. The multiplicative constant depends only on q. -/
theorem construction :
    let T := i.output hq
    let l := (i.run hq).1
    (i.yes ↔ T.yes) ∧ T.outer ∧ T.narrow ∧
    (∀ a b : T.U, a ∈ l.nodes ∧
      (T.graph.edge a b ↔ (a,b) ∈ l.edges ∨ (b,a) ∈ l.edges) ∧
      (a ∈ l.source ↔ T.start.occ a = 1) ∧
      (a ∈ l.goal ↔ T.finish.occ a = 1)) ∧
    (i.run hq).2 ≤ timeCap q 1 * (i.n+1)^5 := by
  refine ⟨i.word_iff_slides hq,i.outer hq,i.narrow hq,?_,
    (i.run_bound hq).trans ((Time.degree q).bound i.n)⟩
  rw [i.run_eq hq]
  exact i.emit_correct hq

end Mobile.Input
