module
public import Mobile.CompileEdges
public import Mobile.Routines

@[expose] public section

/-!
# Emitting vertices and the two independent sets

Every vertex has a name consisting of a private path and its index,
or an original edge and an interior vertex of its interlock. We emit
lists of these names. Repeated names denote the same vertex. The
membership theorems identify the lists with the graph and placements
used by the simulation theorem.
-/

namespace Mobile.Emit
open Interlock Interlock.V Interlock.Bank Board.Build

def localVertices (a b : Nat) : List V :=
  [h,u,v] ++ (List.range (6*b)).map (site X) ++
    (List.range (6*a)).map (site B) ++ (List.range (6*a)).map (site Y)

theorem local_mem (a b : Nat) (p : V) (hp : Inside a b p) (hi : interior p = 1) :
    p ∈ localVertices a b := by
  cases p with
  | site r i => cases r <;> simp_all [Inside,len,localVertices]
  | _ => simp_all [localVertices,interior]

variable {W E : Type} (G : Board W E) (A P : Nat) (hp : 0 < P)

def vertices (ws : List W) (es : List E) : List (Node G A P) :=
  ws.flatMap (fun w => (List.finRange (2*P)).map (fun i => Sum.inl (w,i))) ++
    es.flatMap (fun e => (localVertices (CapL G A e) (CapR G A e)).map (identify G A P hp e))

theorem vertices_mem {ws : List W} {es : List E} (hw : ∀ w, w ∈ ws) (he : ∀ e, e ∈ es)
    (i : Node G A P) : i ∈ vertices G A P hp ws es := by
  apply List.mem_append.mpr
  rcases i with ⟨w,i⟩|⟨e,p⟩
  · exact Or.inl (List.mem_flatMap.mpr ⟨w,hw w,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩)
  · refine Or.inr (List.mem_flatMap.mpr ⟨e,he e,List.mem_map.mpr
      ⟨p.val,local_mem _ _ _ p.property.1 p.property.2,?_⟩⟩)
    rw [identify_eq,embed_core]

theorem vertices_bound (ws : List W) (es : List E) (K : Nat)
    (hk : ∀ e b, G.cost e b ≤ K) :
    (vertices G A P hp ws es).length ≤ ws.length*(2*P) + es.length*(18*(A+K)+5) := by
  rw [vertices,List.length_append]
  apply Nat.add_le_add (flat_bound _ _ _ _) (flat_bound _ _ _ _)
  · intro w
    simp
  · intro e
    have := hk e false
    have := hk e true
    simp only [localVertices,List.length_map,List.length_range,List.length_append,
      List.length_cons,List.length_nil,CapL,CapR]
    omega

open Path

/-- Reading a private path takes just a parity test and two comparisons,
without materializing the list of path bits for each queried vertex. -/
def pathEntry (P d i : Nat) : Int :=
  if 2*d ≤ i ∧ i < 2*P ∧ i%2 = 1 then 1 else 0

theorem pair_formula (P i : Nat) : entry (pairs P) i = pathEntry P 0 i := by
  induction P generalizing i with
  | zero => simp [pairs,entry,pathEntry]
  | succ P ih =>
    match i with
    | 0 => simp [pairs,entry,pathEntry]
    | 1 => simp [pairs,entry,pathEntry]; omega
    | i+2 =>
      simp only [pairs,entry,ih,pathEntry]
      split <;> split <;> first | rfl | omega

theorem path_formula (P d i : Nat) (hd : d ≤ P) :
    entry (Path.standard P d) i = pathEntry P d i := by
  induction d generalizing P i with
  | zero => simpa [Path.standard] using pair_formula P i
  | succ d ih =>
    obtain _|P := P
    · omega
    have step : Path.standard (P+1) (d+1) = false :: false :: Path.standard P d := by
      simp only [Path.standard,Nat.mul_succ,List.replicate_succ,List.cons_append,
        Nat.succ_sub_succ_eq_sub]
    rw [step]
    match i with
    | 0 => simp [entry,pathEntry]
    | 1 => simp [entry,pathEntry]; omega
    | i+2 =>
      simp only [entry,ih P i (by omega),pathEntry]
      split <;> split <;> first | rfl | omega

variable [DecidableEq W]

def markAt (s : State W E) : Node G A P → Int
  | .inl (w,i) => pathEntry P (if w = s.v then A+s.q else 0) i.val
  | .inr ⟨e,p⟩ =>
    let a := CapL G A e
    let b := CapR G A e
    place a b (if s.h e then fullY a b else fullX a) p.val

theorem markAt_eq (s : State W E) (bd : A+s.q ≤ P) (i : Node G A P) :
    markAt G A P s i = ((encode G A hp s).occ i : Int) := by
  have shape := single_ok bd s.v (fun e => (full_legal G A s.h e).1)
  unfold encode
  rw [shape.occ hp i]
  rcases i with ⟨w,i⟩|⟨e,p⟩
  · simp only [markAt,raw,single,std]
    rw [path_formula _ _ _ (by split <;> omega)]
    by_cases h : w = s.v <;> simp [h]
  · rfl


def tokens (ws : List W) (es : List E) (s : State W E) : List (Node G A P) :=
  (vertices G A P hp ws es).filter fun i => markAt G A P s i = 1

theorem tokens_mem {ws : List W} {es : List E} (hw : ∀ w, w ∈ ws) (he : ∀ e, e ∈ es)
    (s : State W E) (bd : A+s.q ≤ P) (i : Node G A P) :
    i ∈ tokens G A P hp ws es s ↔ (encode G A hp s).occ i = 1 := by
  simp [tokens,vertices_mem G A P hp hw he i,markAt_eq G A P hp s bd i]
  omega

end Mobile.Emit


namespace Mobile.Compile
open Physical

variable (H : Words.Digraph) [DecidableRel H] (q n : Nat) (hq : 0 < q)
    (C : Nat)

def vertexList : List (Site H q n hq C) :=
  Emit.vertices (graph H q n hq) _ _ (pathPositive H q n hq C)
    (ws (compiled H q n)) (es (compiled H q n))

def tokenList (s : Configuration H q n) : List (Site H q n hq C) :=
  Emit.tokens (graph H q n hq) _ _ (pathPositive H q n hq C)
    (ws (compiled H q n)) (es (compiled H q n)) s

theorem vertexList_mem (i : Site H q n hq C) : i ∈ vertexList H q n hq C :=
  Emit.vertices_mem _ _ _ _ (ws_mem _) (es_mem _) i

theorem tokenList_mem {s : Configuration H q n}
    (hs : (graph H q n hq).Admissible C s) (i : Site H q n hq C) :
    i ∈ tokenList H q n hq C s ↔ (Board.Build.image (graph H q n hq) C s).occ i = 1 := by
  apply Emit.tokens_mem _ _ _ (pathPositive H q n hq C) (ws_mem _) (es_mem _)
  have := hs.1
  unfold Board.total at this
  omega

theorem vertexList_bound (hc : C ≤ conservedCap q n) :
    (vertexList H q n hq C).length ≤ vertexCap q n := by
  apply (Emit.vertices_bound _ _ _ _ _ _ _ (price_bound H q n hq)).trans
  have ha : shift H q n hq C ≤ offsetCap q n := offset_bound H q n hq hc
  have hp : shift H q n hq C + C ≤ pathCap q n := Nat.add_le_add ha hc
  simp only [ws,es,List.length_map,rectangle_len,compiled_length]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hp))
    (Nat.mul_le_mul_left _ (by omega))

theorem tokenList_bound (hc : C ≤ conservedCap q n) (s : Configuration H q n) :
    (tokenList H q n hq C s).length ≤ vertexCap q n :=
  (List.length_filter_le _ _).trans (vertexList_bound H q n hq C hc)



end Mobile.Compile
