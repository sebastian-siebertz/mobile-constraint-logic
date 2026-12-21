module
public import Mobile.CompileSize

@[expose] public section

/-!
# Generating a polynomial list of edge candidates

This executable construction emits an undirected edge list. It accepts
covering enumerations, which need not be duplicate-free. It checks every
pair of original vertices for ordinary adjacency, generates consecutive
edges on each private path, and scans each bank once. Generated edges
are interpreted in either direction.
-/

namespace Mobile.Emit
open Interlock Interlock.V Interlock.Bank

theorem flat_bound {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (h : ∀ a, (f a).length ≤ k) :
    (xs.flatMap f).length ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have := h a
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

def bank (r : Bank) (k : Nat) : List (V × V) :=
  (List.range k).flatMap fun i =>
    (site r i, site r (i+1)) :: if i % 3 = 1 then [] else [(ctrl r, site r i)]

def localEdges (a b : Nat) : List (V × V) :=
  [(x,y),(x,u),(y,u),(h,u),(h,v),(u,v),(h,site X 0),(v,site B 0),(u,site Y 0)] ++
    bank X (6*b) ++ bank B (6*a) ++ bank Y (6*a)

theorem bank_bound (r : Bank) (k : Nat) : (bank r k).length ≤ k*2 := by
  unfold bank
  conv => rhs; lhs; rw [← List.length_range (n:=k)]
  apply flat_bound
  intro i
  split <;> simp

theorem local_bound (a b : Nat) :
    (localEdges a b).length ≤ 9 + 12*b + 24*a := by
  have := bank_bound X (6*b)
  have := bank_bound B (6*a)
  have := bank_bound Y (6*a)
  simp only [localEdges,List.length_cons,List.length_nil,List.length_append]
  omega

theorem bank_sound {r : Bank} {k : Nat} {s t : V} (hm : (s,t) ∈ bank r k) :
    Edge s t := by
  obtain ⟨i,_,he⟩ := List.mem_flatMap.mp hm
  rcases List.mem_cons.mp he with hi|hi
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hi
    exact .line r i
  · split at hi
    · contradiction
    rw [List.mem_singleton] at hi
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hi
    exact .fan r i (by assumption)

theorem local_sound {a b : Nat} {s t : V} (hm : (s,t) ∈ localEdges a b) :
    Edge s t := by
  simp only [localEdges,List.mem_append] at hm
  rcases hm with ((base|hx)|hb)|hy
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at base
    rcases base with h|h|h|h|h|h|h|h|h
    all_goals obtain ⟨rfl,rfl⟩ := h
    all_goals constructor
  · exact bank_sound hx
  · exact bank_sound hb
  · exact bank_sound hy

theorem bank_mem {r : Bank} {a b : Nat} {e : V × V}
    (hm : e ∈ bank r (6 * len a b r)) : e ∈ localEdges a b := by
  cases r <;> simp [localEdges,len] at * <;> simp [hm]

theorem local_complete {s t : V} {a b : Nat}
    (hs : Inside a b s) (ht : Inside a b t) (he : Edge s t) :
    (s,t) ∈ localEdges a b := by
  cases he with
  | line r i =>
    apply bank_mem (r := r)
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hs,List.mem_cons_self⟩
  | fan r i h =>
    apply bank_mem (r := r)
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr ht,by simp [h]⟩
  | ext => contradiction
  | other => contradiction
  | _ => simp [localEdges]

instance decInside (a b : Nat) (p : V) : Decidable (Inside a b p) := by
  cases p <;> unfold Inside <;> infer_instance


open Board.Build
variable {W E : Type} (G : Board W E) (A P : Nat) (hp : 0 < P)

/-- Machine-readable version of 'embed', selecting the port or a new
interior vertex by a finite test. -/
def identify (e : E) (p : V) : Node G A P :=
  if h : InLock G A e p ∧ interior p = 1 then .inr ⟨e,⟨p,h⟩⟩
  else .inl (G.port e (decide (p = .y)),⟨0,by omega⟩)

theorem identify_eq (e : E) (p : V) :
    identify G A P hp e p = embed G A P hp e p := by
  unfold identify embed
  split <;> simp_all [portId]

inductive Trial (W E : Type) where
  | path (w : W) (k : Nat)
  | plain (a b : W)
  | lock (e : E) (p r : V)

def trials (ws : List W) (es : List E) : List (Trial W E) :=
  ws.flatMap (fun w => (List.range (2*P)).map (Trial.path w)) ++
    (ws ×ˢ ws).map (fun p => .plain p.1 p.2) ++
    es.flatMap (fun e => (localEdges (CapL G A e) (CapR G A e)).map
      (fun p => .lock e p.1 p.2))

theorem trial_bound (ws : List W) (es : List E) (K : Nat)
    (hk : ∀ e b, G.cost e b ≤ K) :
    (trials G A P ws es).length ≤
      ws.length * (2*P) + ws.length * ws.length + es.length * (9 + 36*(A+K)) := by
  simp only [trials,List.length_append,List.length_map,List.length_product]
  apply Nat.add_le_add (Nat.add_le_add_right _ _)
  · apply flat_bound
    intro e
    rw [List.length_map]
    have := local_bound (CapL G A e) (CapR G A e)
    have := hk e true
    have := hk e false
    unfold CapL CapR at *
    omega
  · apply flat_bound
    intro w
    simp

variable [DecidableEq W] [DecidableEq E] [DecidableRel G.adj]

def emit : Trial W E → Option (Node G A P × Node G A P)
  | .path w k =>
    if h : k+1 < 2*P then
      some (.inl (w,⟨k,by omega⟩),.inl (w,⟨k+1,h⟩))
    else none
  | .plain a b =>
    if a ≠ b ∧ G.adj a b then
      some (.inl (a,⟨0,by omega⟩),.inl (b,⟨0,by omega⟩))
    else none
  | .lock e p r =>
    let i := identify G A P hp e p
    let j := identify G A P hp e r
    if InLock G A e p ∧ InLock G A e r ∧ i ≠ j then some (i,j) else none

def edges (ws : List W) (es : List E) :=
  (trials G A P ws es).filterMap (emit G A P hp)


theorem emitted_sound {ws : List W} {es : List E} {i j : Node G A P}
    (hm : (i,j) ∈ edges G A P hp ws es) : Link G A P hp i j := by
  obtain ⟨t,ht,he⟩ := List.mem_filterMap.mp hm
  simp only [trials,List.mem_append,List.mem_map,List.mem_flatMap] at ht
  rcases ht with (⟨w,_,k,_,rfl⟩|⟨⟨w,z⟩,_,rfl⟩)|⟨e,_,⟨p,r⟩,hr,rfl⟩
  · simp only [emit] at he
    split at he <;> try contradiction
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
    exact .path _ _ _ (.inl rfl)
  · simp only [emit] at he
    split at he <;> try contradiction
    rename_i h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
    exact .plain _ _ h.1 h.2
  · simp only [emit,identify_eq] at he
    split at he <;> try contradiction
    rename_i h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
    exact .lock e p r h.1 h.2.1 (.inl (local_sound hr)) h.2.2

variable {ws : List W} {es : List E}

theorem emit_path (w : W) (hw : w ∈ ws) (i j : Fin (2*P)) (step : i.val + 1 = j.val) :
    (.inl (w,i),.inl (w,j)) ∈ edges G A P hp ws es := by
  refine List.mem_filterMap.mpr ⟨.path w i.val,?_,?_⟩
  · simp only [trials,List.mem_append,List.mem_flatMap,List.mem_map]
    exact .inl (.inl ⟨w,hw,i.val,List.mem_range.mpr i.isLt,rfl⟩)
  · simp [emit,step]

theorem emit_plain (w z : W) (hw : w ∈ ws) (hz : z ∈ ws) (hn : w ≠ z) (ha : G.adj w z) :
    (portId G A P hp w,portId G A P hp z) ∈ edges G A P hp ws es := by
  refine List.mem_filterMap.mpr ⟨.plain w z,?_,?_⟩
  · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
      (List.mem_map.mpr ⟨(w,z),List.mem_product.mpr ⟨hw,hz⟩,rfl⟩))))
  · simp [emit,portId,hn,ha]

theorem emit_lock (e : E) (he : e ∈ es) (p r : V) (ip : InLock G A e p)
    (ir : InLock G A e r) (ha : Edge p r) (hn : embed G A P hp e p ≠ embed G A P hp e r) :
    (embed G A P hp e p,embed G A P hp e r) ∈ edges G A P hp ws es := by
  refine List.mem_filterMap.mpr ⟨.lock e p r,?_,?_⟩
  · exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨e,he,
      List.mem_map.mpr ⟨(p,r),local_complete ip ir ha,rfl⟩⟩))
  · simp [emit,identify_eq,ip,ir,hn]

theorem emitted_iff (hw : ∀ w, w ∈ ws) (he : ∀ e, e ∈ es) (i j : Node G A P) :
    (graph G A P hp).edge i j ↔
      (i,j) ∈ edges G A P hp ws es ∨ (j,i) ∈ edges G A P hp ws es := by
  constructor
  · intro h
    change Link G A P hp i j at h
    cases h with
    | path w i j step =>
      rcases step with a|a
      · exact .inl (emit_path G A P hp w (hw w) i j a)
      · exact .inr (emit_path G A P hp w (hw w) j i a)
    | plain w z n a => exact .inl (emit_plain G A P hp w z (hw w) (hw z) n a)
    | lock e p r ip ir a n =>
      rcases a with a|a
      · exact .inl (emit_lock G A P hp e (he e) p r ip ir a n)
      · exact .inr (emit_lock G A P hp e (he e) r p ir ip a n.symm)
  · rintro (a|a)
    · exact emitted_sound G A P hp a
    · exact (graph G A P hp).symm (emitted_sound G A P hp a)

end Mobile.Emit


namespace Mobile.Physical
open Score

/-- Arithmetic test for the five ordinary edge types. -/
def ordinaryTest (x y : Pair) : Prop :=
  (x.2 = 0 ∧ y.2 = 0 ∧ y.1 = x.1+1) ∨
    ((x.2 = 1 ∧ y.2 = -1 ∨ x.2 = 3 ∧ y.2 = -2 ∨ x.2 = 2 ∧ y.2 = -1 ∨
      x.2 = 2 ∧ y.2 = -2) ∧ y.1 = x.1+2)

theorem ordinary_iff (x y : Pair) : Link x y ↔ ordinaryTest x y := by
  constructor
  · intro h
    cases h with
    | zig => exact .inl ⟨rfl,rfl,rfl⟩
    | match0 => exact .inr ⟨.inl ⟨rfl,rfl⟩,by simp; omega⟩
    | match1 => exact .inr ⟨.inr (.inl ⟨rfl,rfl⟩),by simp; omega⟩
    | write0 => exact .inr ⟨.inr (.inr (.inl ⟨rfl,rfl⟩)),by simp; omega⟩
    | write1 => exact .inr ⟨.inr (.inr (.inr ⟨rfl,rfl⟩)),by simp; omega⟩
  · rcases x with ⟨i,a⟩
    rcases y with ⟨j,b⟩
    simp only [ordinaryTest]
    rintro (⟨rfl,rfl,rfl⟩|⟨e,rfl⟩)
    · exact .zig _
    · have h₁ : i = (i+1)-1 := by omega
      have h₂ : i+2 = i+1+1 := by omega
      rw [h₂]
      conv => lhs; lhs; rw [h₁]
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .match0 _
      · exact .match1 _
      · exact .write0 _
      · exact .write1 _

def decideLink (x y : Pair) : Decidable (Link x y) :=
  letI : Decidable (ordinaryTest x y) := by unfold ordinaryTest; infer_instance
  decidable_of_iff _ (ordinary_iff x y).symm

@[instance_reducible] def decideAdj (P : Program) (D : Int) (large : Large P D) :
    DecidableRel (board P D large).adj := by
  intro x y
  letI := decideLink x.val y.val
  letI := decideLink y.val x.val
  change Decidable (Link x.val y.val ∨ Link y.val x.val)
  infer_instance

def rectangle (P : Program) : List (Rectangle P) :=
  List.finRange (P.length+2) ×ˢ List.finRange 6

theorem rectangle_mem (P : Program) (i : Rectangle P) : i ∈ rectangle P := by
  exact List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩

theorem rectangle_len (P : Program) : (rectangle P).length = (P.length+2)*6 := by
  rw [rectangle,List.length_product,List.length_finRange,List.length_finRange]

def ws (P : Program) := (rectangle P).map (vertexAt P)
def es (P : Program) := (rectangle P).map (edgeAt P)

theorem ws_mem (P : Program) (w : V P) : w ∈ ws P := by
  obtain ⟨i,rfl⟩ := vertex_surjective P w
  exact List.mem_map.mpr ⟨i,rectangle_mem P i,rfl⟩

theorem es_mem (P : Program) (e : E P) : e ∈ es P := by
  obtain ⟨i,rfl⟩ := edge_surjective P e
  exact List.mem_map.mpr ⟨i,rectangle_mem P i,rfl⟩

end Mobile.Physical


namespace Mobile.Compile
open Physical

/-- Upper bound on the number of edge candidates considered, including
ordinary nonedges and out-of-bank successor candidates. -/
def trialsCap (q n : Nat) :=
  slots q n * (2 * pathCap q n) + slots q n * slots q n +
    slots q n * (9 + 36 * (offsetCap q n + priceCap q n))

variable (H : Words.Digraph) [DecidableRel H] (q n : Nat) (hq : 0 < q)
    (C : Nat)

def shift := (graph H q n hq).scale C

theorem pathPositive : 0 < shift H q n hq C + C := by
  have := (graph H q n hq).scale_gt C
  unfold shift
  omega

abbrev Site := Board.Build.Node (graph H q n hq)
  (shift H q n hq C) (shift H q n hq C + C)

local instance : DecidableRel (graph H q n hq).adj :=
  decideAdj _ _ (big H q n hq)

def edgeList : List (Site H q n hq C × Site H q n hq C) :=
  Emit.edges (graph H q n hq) _ _ (pathPositive H q n hq C)
    (ws (compiled H q n)) (es (compiled H q n))

theorem edgeList_iff (i j : Site H q n hq C) :
    (Board.Build.graph (graph H q n hq) _ _ (pathPositive H q n hq C)).edge i j ↔
      (i,j) ∈ edgeList H q n hq C ∨ (j,i) ∈ edgeList H q n hq C :=
  Emit.emitted_iff _ _ _ _ (ws_mem _) (es_mem _) _ _

theorem trials_bound (hc : C ≤ conservedCap q n) :
    (Emit.trials (graph H q n hq) (shift H q n hq C) (shift H q n hq C + C)
      (ws (compiled H q n)) (es (compiled H q n))).length ≤ trialsCap q n := by
  apply (Emit.trial_bound _ _ _ _ _ _ (price_bound H q n hq)).trans
  have ha : shift H q n hq C ≤ offsetCap q n := offset_bound H q n hq hc
  have hp : shift H q n hq C + C ≤ pathCap q n := Nat.add_le_add ha hc
  simp only [ws,es,List.length_map,rectangle_len,compiled_length]
  exact Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hp)) _)
    (Nat.mul_le_mul_left _ (by omega))

theorem edgeList_bound (hc : C ≤ conservedCap q n) :
    (edgeList H q n hq C).length ≤ trialsCap q n :=
  (List.length_filterMap_le _ _).trans (trials_bound H q n hq C hc)

end Mobile.Compile
