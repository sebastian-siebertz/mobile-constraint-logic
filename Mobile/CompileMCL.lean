module
public import Mobile.SmallEmit

@[expose] public section

/-!
# List output and construction costs for the two mobile problems

A weighted record includes both costs, both ports, and the orientations
in both prescribed configurations. Names identify repeated records.
As in 'Mobile.CompileTime', arithmetic and direct access to a prepared
row cost one fixed-size operation. Here we also charge a unit per unary
mark in each fee and balance, including repeated records.
-/

namespace Mobile.Input
open Physical Compile Words

structure BoardLists (W R : Type) where
  nodes : List W
  ordinary : List (W × W)
  weighted : List R
  source : W × Nat
  target : W × Nat

variable {H : Digraph} {q : Nat} [DecidableRel H] (i : Input H q) (hq : 0 < q)

structure OriginalRecord (S : Score.Program) where
  name : E S
  left : V S
  right : V S
  a : Nat
  b : Nat
  initial : Bool
  final : Bool

local instance : DecidableRel (i.G hq).adj :=
  decideAdj _ _ (big H q i.n hq)

def originalRecord (e : E i.program) : OriginalRecord i.program :=
  let r := i.row e
  ⟨e,port i.program e false,port i.program e true,r.left,r.right,r.src,r.dst⟩

def original : BoardLists (V i.program) (OriginalRecord i.program) :=
  let vs := ws i.program
  ⟨vs,(vs ×ˢ vs).filter (fun z => (i.G hq).adj z.1 z.2),
    (es i.program).map i.originalRecord,
    (SmallStrip.one i.program,(Time.balance H q i.n i.u).1),
    (SmallStrip.one i.program,(Time.balance H q i.n i.v).1)⟩

theorem originalRecord_eq (e : E i.program) :
    i.originalRecord e =
      ⟨e,(i.G hq).port e false,(i.G hq).port e true,
        (i.G hq).cost e false,(i.G hq).cost e true,
        (i.endpoint i.u).h e,(i.endpoint i.v).h e⟩ := by
  simp only [originalRecord,row,(Time.fee_spec H q i.n hq _ _).1,
    (Time.orientation_spec H q i.n _ _).1]
  rfl

theorem original_spec :
    let l := i.original hq
    (∀ x, x ∈ l.nodes) ∧
    (∀ x y, (x,y) ∈ l.ordinary ↔ (i.G hq).adj x y) ∧
    (∀ r, r ∈ l.weighted ↔ r =
      ⟨r.name,(i.G hq).port r.name false,(i.G hq).port r.name true,
       (i.G hq).cost r.name false,(i.G hq).cost r.name true,
       (i.endpoint i.u).h r.name,(i.endpoint i.v).h r.name⟩) ∧
    l.source = ((i.endpoint i.u).v,(i.endpoint i.u).q) ∧
    l.target = ((i.endpoint i.v).v,(i.endpoint i.v).q) := by
  refine ⟨ws_mem _,?_,?_,?_,?_⟩
  · intro x y
    simp [original,List.mem_product,ws_mem]
  · intro r
    rw [← i.originalRecord_eq hq]
    constructor
    · intro h
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
      rfl
    · intro h
      exact List.mem_map.mpr ⟨r.name,es_mem _ _,h.symm⟩
  · exact Prod.ext rfl (Time.balance_spec H q i.n i.u).1
  · exact Prod.ext rfl (Time.balance_spec H q i.n i.v).1

def binary : BoardLists (i.unitVertices hq) (Stretch.Record (i.augmented hq)) :=
  ⟨i.vs hq,i.ordinaryList hq,i.weightedList hq,
    (.inl (.inr (false,false)),1),(.inl (.inr (true,false)),1)⟩

theorem binary_spec :
    let l := i.binary hq
    (∀ x, x ∈ l.nodes) ∧
    (∀ x y, (x,y) ∈ l.ordinary ↔ (i.unitBoard hq).adj x y) ∧
    (∀ r, r ∈ l.weighted ↔ r =
      ⟨r.name,(i.unitBoard hq).port r.name false,(i.unitBoard hq).port r.name true,
       (i.unitBoard hq).cost r.name false,(i.unitBoard hq).cost r.name true,
       (i.leaf hq false).h r.name,(i.leaf hq true).h r.name⟩) ∧
    l.source = ((i.leaf hq false).v,(i.leaf hq false).q) ∧
    l.target = ((i.leaf hq true).v,(i.leaf hq true).q) :=
  ⟨i.vs_mem hq,i.ordinary_mem hq,i.weighted_mem hq,rfl,rfl⟩


/-- Test one ordered pair per rectangle-address pair. Write each
weighted header with both fees in unary and the two agents with their
balances. The setup pass includes computation of all these numbers. -/
def originalWork :=
  let l := i.original hq
  i.setup + l.nodes.length + (l.nodes ×ˢ l.nodes).length +
    (l.weighted.map fun r => 1+r.a+r.b).sum + 2 + l.source.2 + l.target.2

def originalCap (q n : Nat) :=
  setupCap q n + slots q n + slots q n * slots q n +
    slots q n * (1 + 2*priceCap q n) + 2 + cashCap q n + cashCap q n

theorem original_bound : i.originalWork hq ≤ originalCap q i.n := by
  have hw : (ws i.program).length = slots q i.n := by
    simp [ws,rectangle_len,program,compiled_length,slots]
  have he : (es i.program).length = slots q i.n := by
    simp [es,rectangle_len,program,compiled_length,slots]
  have h : ((i.original hq).weighted.map fun r => 1+r.a+r.b).sum ≤
      slots q i.n * (1 + 2*priceCap q i.n) := by
    simp only [original,List.map_map]
    rw [← he]
    apply Time.sumWork
    intro e
    simp only [Function.comp_apply,i.originalRecord_eq hq]
    rw [Nat.add_assoc,Nat.two_mul]
    exact Nat.add_le_add_left (Nat.add_le_add
      (Compile.price_bound H q i.n hq e false) (Compile.price_bound H q i.n hq e true)) _
  simp only [originalWork,original,List.length_product,hw,(Time.balance_spec H q i.n _).1]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right
      (i.setup_bound hq) _) _) h) _) (i.cash_bound hq i.u)) (i.cash_bound hq i.v)

/-- The binary generator adds the two pendant edges, visits each
subdivision segment, emits the vertices and uses the same weighted
header format. Ordinary adjacency is tested only on the unexpanded
augmented board. Both balances cost one mark. -/
def binaryWork :=
  let l := i.binary hq
  i.setup + i.pads.length + i.lines.length + (i.pads ×ˢ i.pads).length +
    (i.fs hq).length + l.nodes.length +
    (l.weighted.map fun r => 1+r.a+r.b).sum + 2 + l.source.2 + l.target.2

def binaryCap (q n : Nat) :=
  setupCap q n + (slots q n+4) + (slots q n+2) + (slots q n+4)*(slots q n+4) +
    unitEdgeCap q n + unitVertexCap q n + unitEdgeCap q n*4 + 4

theorem binary_bound : i.binaryWork hq ≤ binaryCap q i.n := by
  have h : ((i.binary hq).weighted.map fun r => 1+r.a+r.b).sum ≤ unitEdgeCap q i.n*4 := by
    simp only [binary,weightedList,List.map_map]
    refine (Time.sumWork _ _ 4 ?_).trans (Nat.mul_le_mul_right _ (i.fs_len hq))
    intro f
    change 1 + (i.unitBoard hq).cost f false + (i.unitBoard hq).cost f true ≤ 4
    have := i.unit_cost hq f
    omega
  have a := i.setup_bound hq
  have b := i.fs_len hq
  have c := i.vs_len hq
  simp only [binaryWork,binary,binaryCap,List.length_product,pads_len,lines_len] at h ⊢
  omega

end Mobile.Input


namespace Mobile.Time
open Compile Input Poly

/-- Both generators have degree at most four, including unary output
for the original board. -/
theorem board_degrees (q : Nat) :
    Poly 4 (originalCap q) ∧ Poly 4 (binaryCap q) := by
  have m : Poly 1 (channels q) :=
    mul (const 2) (add (mul var (const (q*(q+1)+1))) (const 1))
  have a : Poly 2 (amplitude q) :=
    add (const (3*q+1)) (mul (add var (const 1))
      (add (mul (const (6*q)) (add m (const 1))) (const (3*q))))
  have d : Poly 3 (penalty q) := add (const 2) (mul (add m (const 1)) a)
  have s : Poly 1 (slots q) := mul (add m (const 2)) (const 6)
  have k : Poly 3 (priceCap q) := mul (const 6) d
  have c : Poly 3 (cashCap q) := mul (const 8) d
  have b : Poly 2 (balanceCap q) :=
    add (add (mul m (add (add var m) (const 4))) (mul (const 3) m)) (const 1)
  have t : Poly 2 (setupCap q) :=
    add (add (add (add (add (add
      (add (mul var (const (2+q*(4*q+2)+(2+q*(2*q+2))))) (const 2))
      (mul (const 5) (add var var))) (mul (const 4) s)) (const 1)) b) b)
      (mul s (add (add (mul (const 6) m) (mul (const 2) var)) (const 20)))
  have e : Poly 4 (unitEdgeCap q) := mul (add s (const 2)) (mul (const 2) c)
  have v : Poly 4 (unitVertexCap q) := add (add s (const 4)) e
  constructor
  · exact add (add (add (add (add (add t s) (mul s s))
      (mul s (add (const 1) (mul (const 2) k)))) (const 2)) c) c
  · exact add (add (add (add (add (add (add t (add s (const 4))) (add s (const 2)))
      (mul (add s (const 4)) (add s (const 4)))) e) v) (mul e (const 4))) (const 4)

end Mobile.Time

namespace Mobile.Input
open Words

variable {H : Digraph} {q : Nat} [DecidableRel H] (i : Input H q) (hq : 0 < q)

/-- 'original_spec' identifies the emitted lists for this reduction. -/
theorem original_construction :
    (i.yes ↔ (i.G hq).Walk (i.endpoint i.u) (i.endpoint i.v)) ∧
    i.originalWork hq ≤ originalCap q 1 * (i.n+1)^4 :=
  ⟨i.word_iff_board hq,(i.original_bound hq).trans ((Time.board_degrees q).1.bound i.n)⟩

/-- 'binary_spec' identifies the emitted lists for this reduction. -/
theorem binary_construction :
    (i.yes ↔ (i.unitBoard hq).Walk (i.leaf hq false) (i.leaf hq true)) ∧
    i.binaryWork hq ≤ binaryCap q 1 * (i.n+1)^4 :=
  ⟨i.word_iff_unit hq,(i.binary_bound hq).trans ((Time.board_degrees q).2.bound i.n)⟩

end Mobile.Input
