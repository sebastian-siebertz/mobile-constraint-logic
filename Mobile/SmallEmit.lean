module
public import Mobile.SmallResult
public import Mobile.CompileTime

/-! # Emitting the binary-cost board

As for the sliding instance, the lists allow repeated names. Each
weighted record includes both costs and both prescribed orientations.
The only products of two vertex lists are on the unexpanded board.
-/
@[expose] public section
namespace Mobile
open Words Physical Compile Sum

namespace Stretch
variable {V E : Type} (G : Board V E)

def pathEdges (e : E) : List (F G) :=
  (List.finRange (size G e).toNat).map fun j =>
    ⟨(e,(j.val:ℤ)),by have := j.isLt; simp only; omega⟩

theorem path_mem (f : F G) : f ∈ pathEdges G f.val.1 := by
  have := f.property
  refine List.mem_map.mpr ⟨⟨f.val.2.toNat,by omega⟩,List.mem_finRange _,?_⟩
  apply Subtype.ext
  exact Prod.ext rfl (Int.toNat_of_nonneg this.1)

def allEdges (es : List E) := es.flatMap (pathEdges G)

theorem allEdges_mem {es : List E} (h : ∀ e, e ∈ es) (f : F G) : f ∈ allEdges G es :=
  List.mem_flatMap.mpr ⟨f.val.1,h _,path_mem G f⟩

theorem allEdges_length (es : List E) (K : ℕ) (cap : ∀ e b, G.cost e b ≤ K) :
    (allEdges G es).length ≤ es.length*(2*K) := by
  apply Emit.flat_bound
  intro e
  have := cap e false
  have := cap e true
  rw [pathEdges,List.length_map,List.length_finRange]
  unfold size
  omega

def allVertices (ws : List V) (fs : List (F G)) : List (W G) :=
  ws.map inl ++ fs.map fun f => (stretch G).port f false

theorem allVertices_mem {ws : List V} {fs : List (F G)}
    (hw : ∀ u, u ∈ ws) (hf : ∀ f, f ∈ fs) (u : W G) : u ∈ allVertices G ws fs := by
  apply List.mem_append.mpr
  cases u with
  | inl v => exact .inl (List.mem_map.mpr ⟨v,hw v,rfl⟩)
  | inr v =>
    let f : F G := ⟨v.val,le_of_lt v.property.1,v.property.2⟩
    refine .inr (List.mem_map.mpr ⟨f,hf f,?_⟩)
    simp [stretch,endPos,place,f,v.property]

structure Record (G : Board V E) where
  name : F G
  left : W G
  right : W G
  a : ℕ
  b : ℕ
  initial : Bool
  final : Bool

def record (h k : E → Bool) (f : F G) : Record G :=
  ⟨f,(stretch G).port f false,(stretch G).port f true,
    (stretch G).cost f false,(stretch G).cost f true,h f.val.1,k f.val.1⟩

end Stretch

namespace Input
variable {H : Digraph} {q : ℕ} [DecidableRel H] (i : Input H q) (hq : 0 < q)

def pads : List (Pendant.W (V i.program)) :=
  (ws i.program).map inl ++
    [inr (false,false),inr (false,true),inr (true,false),inr (true,true)]

def lines : List (Pendant.F (E i.program)) :=
  (es i.program).map inl ++ [inr false,inr true]

theorem pads_mem (u : Pendant.W (V i.program)) : u ∈ i.pads := by
  rcases u with v | ⟨a,b⟩
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨v,ws_mem _ _,rfl⟩))
  · cases a <;> cases b <;> simp [pads]

theorem lines_mem (e : Pendant.F (E i.program)) : e ∈ i.lines := by
  rcases e with f|s
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨f,es_mem _ _,rfl⟩))
  · cases s <;> simp [lines]

theorem pads_len : i.pads.length = slots q i.n + 4 := by
  simp [pads,ws,rectangle_len,program,compiled_length,slots]

theorem lines_len : i.lines.length = slots q i.n + 2 := by
  simp [lines,es,rectangle_len,program,compiled_length,slots]

def fs := Stretch.allEdges (i.augmented hq) i.lines
def vs := Stretch.allVertices (i.augmented hq) i.pads (i.fs hq)

theorem fs_mem (f : i.unitEdges hq) : f ∈ i.fs hq :=
  Stretch.allEdges_mem _ i.lines_mem f

theorem vs_mem (v : i.unitVertices hq) : v ∈ i.vs hq :=
  Stretch.allVertices_mem _ i.pads_mem (i.fs_mem hq) v

theorem fs_len : (i.fs hq).length ≤ unitEdgeCap q i.n := by
  have h := Stretch.allEdges_length _ i.lines _ (i.charge_bound hq)
  rw [i.lines_len] at h
  exact h

theorem vs_len : (i.vs hq).length ≤ unitVertexCap q i.n := by
  simp only [vs,Stretch.allVertices,List.length_append,List.length_map,i.pads_len]
  exact Nat.add_le_add (Nat.le_refl _) (i.fs_len hq)

local instance : DecidableRel (i.G hq).adj :=
  decideAdj _ _ (big H q i.n hq)

/-- An ordinary edge test on the augmented board, before subdivision. -/
def flag : Pendant.W (V i.program) → Pendant.W (V i.program) → Bool
  | inl a, inl b => decide ((i.G hq).adj a b)
  | inl a, inr (_,b) => decide (a = SmallStrip.one i.program) && b
  | inr (_,b), inl a => decide (a = SmallStrip.one i.program) && b
  | inr _, inr _ => false

theorem flag_spec (x y : Pendant.W (V i.program)) :
    i.flag hq x y = true ↔ (i.augmented hq).adj x y := by
  constructor
  · rcases x with a | ⟨j,b⟩ <;> rcases y with c | ⟨k,d⟩ <;> simp [flag]
    · exact Pendant.Link.plain
    · rintro rfl rfl
      exact .out _
    · rintro rfl rfl
      exact .back _
  · intro h
    cases h with
    | plain h => exact decide_eq_true h
    | out | back => simp [flag]

def ordinaryList : List (i.unitVertices hq × i.unitVertices hq) :=
  ((i.pads ×ˢ i.pads).filter fun z => i.flag hq z.1 z.2).map
    fun z => (inl z.1,inl z.2)

theorem ordinary_mem (x y : i.unitVertices hq) :
    (x,y) ∈ i.ordinaryList hq ↔ (i.unitBoard hq).adj x y := by
  change _ ↔ ∃ a b, x = inl a ∧ y = inl b ∧ (i.augmented hq).adj a b
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,ha,hb⟩ := List.mem_map.mp h
    exact ⟨a,b,(congrArg Prod.fst hb).symm,(congrArg Prod.snd hb).symm,
      (i.flag_spec hq a b).mp (List.mem_filter.mp ha).2⟩
  · rintro ⟨a,b,rfl,rfl,h⟩
    exact List.mem_map.mpr ⟨(a,b),List.mem_filter.mpr
      ⟨List.mem_product.mpr ⟨i.pads_mem a,i.pads_mem b⟩,(i.flag_spec hq a b).mpr h⟩,rfl⟩

def rowHead (j : Bool) : Pendant.F (E i.program) → Bool
  | inl e => if j then (i.row e).dst else (i.row e).src
  | inr k => k != j

theorem rowHead_eq (j : Bool) :
    i.rowHead j = (Pendant.start (V := V i.program) (i.endpoint (i.word j)).h j).h := by
  funext e
  cases e with
  | inl e =>
    cases j
    · exact (Time.orientation_spec H q i.n i.u e).1
    · exact (Time.orientation_spec H q i.n i.v e).1
  | inr => rfl

def weightedList : List (Stretch.Record (i.augmented hq)) :=
  (i.fs hq).map (Stretch.record (i.augmented hq) (i.rowHead false) (i.rowHead true))

theorem weighted_mem (r : Stretch.Record (i.augmented hq)) :
    r ∈ i.weightedList hq ↔
      r = ⟨r.name,(i.unitBoard hq).port r.name false,(i.unitBoard hq).port r.name true,
        (i.unitBoard hq).cost r.name false,(i.unitBoard hq).cost r.name true,
        (i.leaf hq false).h r.name,(i.leaf hq true).h r.name⟩ := by
  rw [weightedList,rowHead_eq,rowHead_eq]
  constructor
  · intro h
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
    rfl
  · intro h
    exact List.mem_map.mpr ⟨r.name,i.fs_mem hq _,h.symm⟩

end Input
end Mobile
