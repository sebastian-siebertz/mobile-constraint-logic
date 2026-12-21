module
public import Mobile.Spine
public import Mobile.Strip
public import Mobile.ZigzagOuter

/-! # Geometry of the compiled board

The compiled board always uses binary channels. Translate its vertex
coordinates (weighted component, depth) to the block and slot order of
§3.3. We check the full edge relation, including the weighted paths.
-/
@[expose] public section
noncomputable section
namespace Mobile
namespace Board
variable {W F : Type} (G : Board W F)

def WeightedAdj (x y : W) : Prop :=
  ∃ e b, G.port e b = x ∧ G.port e (!b) = y

def underlying (x y : W) : Prop := G.adj x y ∨ G.WeightedAdj x y

/-- Each component has a separate integer label. Within a component the
occupied levels form an interval and the edges join consecutive levels. -/
structure PathForest where
  component : W → ℤ
  level : W → ℤ
  inj : ∀ {x y}, component x = component y → level x = level y → x = y
  edges : ∀ x y, G.WeightedAdj x y ↔ component x = component y ∧
    (level x + 1 = level y ∨ level y + 1 = level x)
  interval : ∀ x y, component x = component y → ∀ k, level x ≤ k → k ≤ level y →
    ∃ z, component z = component x ∧ level z = k

end Board

namespace Physical.Geometry
open Bandwidth Slot
variable {S : Score.Program} {D : ℤ}

def types (S : Score.Program) := List.replicate S.length true

def encode (x : Pair) : Cell :=
  ((if x.2 < 0 then x.1-1 else if x.2 = 0 then x.1 else x.1+1).toNat,
    if x.2 = -2 then l1 else if x.2 = -1 then l0 else if x.2 = 0 then centre
    else if x.2 = 1 then r0 else if x.2 = 2 then p0 else r1)

def decode (v : Cell) : Pair := (anchor v,depth v)

theorem read {x : Pair} (h : Allowed S x) : decode (encode x) = x := by
  rcases x with ⟨i,d⟩
  have a := Strip.levels h
  simp only [Allowed] at h
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [decode,encode,depth,anchor] <;> omega

theorem encode_valid {x : Pair} (h : Allowed S x) : valid (types S) (encode x) := by
  rcases x with ⟨i,d⟩
  have a := Strip.levels h
  simp only [Allowed, Score.Program.scan] at h
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [encode,valid,present,types,interior,binary,List.getElem?_replicate] <;>
    first | omega | split <;> simp <;> omega

theorem decode_valid {v : Cell} (h : valid (types S) v) : Allowed S (decode v) := by
  rcases v with ⟨i,s⟩
  cases s <;> simp [Allowed,Score.Program.scan,decode,depth,anchor,valid,present,
    types,interior] at * <;> omega

theorem write {v : Cell} (h : valid (types S) v) : encode (decode v) = v := by
  rcases v with ⟨i,s⟩
  cases s <;> simp [decode,encode,depth,anchor,valid,present,types,interior] at *

def cell (x : V S) : Cell := encode x.val

theorem cell_ok (x : V S) : valid (types S) (cell x) := encode_valid x.property

theorem coordinates (x : V S) :
    anchor (cell x) = x.val.1 ∧ depth (cell x) = x.val.2 :=
  Prod.mk.inj (read x.property)

theorem cell_inj : Function.Injective (cell (S := S)) := by
  intro x y h
  exact Subtype.ext ((read x.property).symm.trans ((congrArg decode h).trans (read y.property)))

theorem link {x y : Pair} (hx : Allowed S x) (h : Link x y) :
    Edge (encode x) (encode y) := by
  have b := hx.1
  cases h with
  | zig i =>
    simp [encode]
    rw [show (i+1).toNat = i.toNat + 1 by simp only at b; omega]
    exact .zig _
  | match0 j => simp [encode]; exact .match0 _
  | match1 j => simp [encode]; exact .match1 _
  | write0 j => simp [encode]; exact .write0 _
  | write1 j => simp [encode]; exact .write1 _

variable (large : Large S D)

theorem weighted (x y : V S) :
    (board S D large).WeightedAdj x y ↔
      x.val.1 = y.val.1 ∧ (x.val.2 + 1 = y.val.2 ∨ y.val.2 + 1 = x.val.2) := by
  constructor
  · rintro ⟨e,(_|_),rfl,rfl⟩
    · exact ⟨rfl,.inl rfl⟩
    · exact ⟨rfl,.inr rfl⟩
  · rintro ⟨root,endpt|endpt⟩
    · have eq : (x.val.1,x.val.2+1) = y.val := Prod.ext root endpt
      exact ⟨⟨x.val,x.property,eq.symm ▸ y.property⟩,false,rfl,Subtype.ext eq⟩
    · have eq : (y.val.1,y.val.2+1) = x.val := Prod.ext root.symm endpt
      exact ⟨⟨y.val,y.property,eq.symm ▸ x.property⟩,true,Subtype.ext eq,rfl⟩

theorem weighted_cells (x y : V S) :
    (board S D large).WeightedAdj x y ↔ Weighted (types S) (cell x) (cell y) := by
  rw [weighted large,weighted_iff (cell_ok x) (cell_ok y),
    (coordinates x).1,(coordinates x).2,(coordinates y).1,(coordinates y).2]

theorem ordinary {x y : V S} (h : (board S D large).adj x y) :
    Adj (types S) (cell x) (cell y) :=
  ⟨cell_ok x,cell_ok y,Or.imp (link x.property) (link y.property) h⟩

theorem edges {x y : V S} (h : (board S D large).underlying x y) :
    Adj (types S) (cell x) (cell y) :=
  h.elim (ordinary large) (fun f => weighted_adj ((weighted_cells large x y).mp f))

def weightedPaths : (board S D large).PathForest where
  component x := x.val.1
  level x := x.val.2
  inj a b := Subtype.ext (Prod.ext a b)
  edges := weighted large
  interval x y same k lo hi := by
    have hx := x.property
    have hy := y.property
    exact ⟨⟨(x.val.1,k),by simp only [Allowed] at hx hy ⊢; omega⟩,rfl,rfl⟩

/-- A bijection, so the bound uses exactly one position per board vertex. -/
def order (S : Score.Program) : V S ≃ Fin (size (types S)) :=
  Equiv.ofBijective (fun x => ordering (types S) ⟨cell x,cell_ok x⟩) (by
    obtain ⟨inj,surj,_⟩ := Bandwidth.bandwidth_six (types S)
    constructor
    · intro x y h
      exact cell_inj (congrArg Subtype.val (inj _ _ h))
    · intro k
      obtain ⟨⟨v,hv⟩,rfl⟩ := surj k
      exact ⟨⟨decode v,decode_valid hv⟩,
        congrArg (ordering (types S)) (Subtype.ext (write hv))⟩)

theorem bandwidth_six {x y : V S} (h : (board S D large).underlying x y) :
    (order S x).val ≤ (order S y).val + 6 :=
  (Bandwidth.bandwidth_six (types S)).2.2
    ⟨cell x,cell_ok x⟩ ⟨cell y,cell_ok y⟩ (edges large h)

def rank (x : V S) : ℤ := pos (cell x)

theorem rank_inj : Function.Injective (rank (S := S)) :=
  fun _ _ h => cell_inj (pos_unique h)

theorem outerplane {x y u v : V S}
    (h : (board S D large).underlying x y) (f : (board S D large).underlying u v) :
    ¬ (rank x < rank u ∧ rank u < rank y ∧ rank y < rank v) :=
  noncrossing (edges large h) (edges large f)

include large in
theorem unit (e : E S) :
    rank (port S e false) + 1 = rank (port S e true) ∨
    rank (port S e true) + 1 = rank (port S e false) :=
  weighted_boundary ((weighted_cells large _ _).mp ⟨e,false,rfl,rfl⟩)

theorem distinct : Function.Injective ((board S D large).gapIndex rank) := by
  intro e f same
  change min (rank (port S e false)) (rank (port S e true)) =
    min (rank (port S f false)) (rank (port S f true)) at same
  have he := unit large e
  have hf := unit large f
  by_cases a : rank (port S e false) = rank (port S f false)
  · exact Subtype.ext (congrArg (fun x : V S => x.val) (rank_inj a))
  have b : rank (port S e false) = rank (port S f true) := by omega
  have c : rank (port S e true) = rank (port S f false) := by omega
  have b' := congrArg (fun x : V S => x.val.2) (rank_inj b)
  have c' := congrArg (fun x : V S => x.val.2) (rank_inj c)
  simp only [port] at b' c'
  omega

def spine : (board S D large).Spine where
  rank := rank
  inj := rank_inj
  nested h f := outerplane large (.inl h) (.inl f)
  unit := unit large
  distinct := distinct large

end Physical.Geometry
end Mobile
