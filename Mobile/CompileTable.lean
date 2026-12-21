module
public import Mobile.CompileBits

@[expose] public section

/-!
# Compiling slots to a table of two labels per channel

Cells for dummies, boundaries, and illegal arcs have equal labels for both
bit settings. Thus every channel can use exactly the same binary graph.
The bit tape is interpreted starting at a variable base index.
-/

namespace Mobile.Compile

open Mobile.Scan Mobile.Scan.Test

structure Cell where
  eval : Bool → Label
  mono : (eval false).f ≤ (eval true).f

def constant (z : Label) : Cell := ⟨fun _ => z, Int.le_refl _⟩

def eval (x : Tape) : Int → List Cell → List Label
  | _, [] => []
  | base, c::cs => c.eval (x base) :: eval x (base+1) cs

theorem eval_length (x : Tape) (base : Int) (cs : List Cell) :
    (eval x base cs).length = cs.length := by
  induction cs generalizing base with
  | nil => rfl
  | cons c cs ih => simp [eval,ih]

theorem eval_append (x : Tape) (base : Int) (cs ds : List Cell) :
    eval x base (cs ++ ds) = eval x base cs ++ eval x (base + cs.length) ds := by
  induction cs generalizing base with
  | nil => simp [eval]
  | cons c cs ih =>
    simp [eval, ih, show base + 1 + (cs.length:Int) = base + (cs.length+1:Int) by omega]

/-- N and M are shared by all the channels. -/
structure Params where
  N : Int
  M : Int
  nonnegN : 0 ≤ N
  nonnegM : 0 ≤ M

namespace Params

variable (R : Params) (H : Words.Digraph) [DecidableRel H] (p : Option Int) (i : Int)

def dummy : Cell := constant (entry R.N R.M i skip)

def recordCell (a : Nat) (d : Int) : Cell where
  eval b := entry R.N R.M i (if Layout.legal H p a d ∧ b then pick a d else skip)
  mono := by
    simp only [Bool.false_eq_true, and_false, ite_false, and_true]
    split
    · exact Score.threshold_mono _ _ R.nonnegN R.nonnegM (.pick a d) (Int.natCast_nonneg a)
    · exact Int.le_refl _

def copyCell (d : Int) (hd : 0 ≤ d) : Cell where
  eval b := entry R.N R.M i (if b then copy d else skip)
  mono := Score.threshold_mono _ _ R.nonnegN R.nonnegM (.copy d) hd

def records (d : Int) : Nat → List Cell
  | 0 => []
  | k+1 => R.recordCell H p i k d :: R.dummy i :: records d k

/-- The suffix with k remaining targets. The recursive call always has
k below q, so taking the positive part is inert on the intended domain. -/
def body (q : Nat) : Nat → List Cell
  | 0 => []
  | k+1 =>
    let d := (q:Int)-(k+1:Int)
    R.records H p i d q ++ R.dummy i ::
      R.copyCell i (max d 0) (by omega) :: body q k

def block (q : Nat) : List Cell :=
  constant (opening R.N R.M i) :: R.dummy i :: R.body H p i q q

def cells (q : Nat) : Option Int → Nat → List Cell
  | _, 0 => [constant ⟨0,0,0⟩, constant ⟨0,0,-(R.N*R.M)⟩]
  | prev, n+1 =>
    R.block H prev (R.N-(n+1:Int)) q ++ cells q (some 0) n

theorem records_len (d : Int) (k : Nat) :
    (R.records H p i d k).length = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [records,ih]; omega

theorem body_len (q k : Nat) :
    (R.body H p i q k).length = k*(2*q+2) := by
  induction k with
  | zero => simp [body]
  | succ k ih => simp [body,records_len,ih,Nat.succ_mul]; omega

theorem block_len (q : Nat) :
    ((R.block H p i q).length : Int) = width q := by
  simp [block,body_len,width]
  grind only

theorem cells_len (q n : Nat) :
    ((R.cells H q p n).length : Int) = Layout.count q n := by
  induction n generalizing p with
  | zero => simp [cells, Layout.count]
  | succ n ih =>
    simp only [cells,List.length_append,Int.natCast_add,block_len,ih,count_width]
    simp [Int.add_mul]; omega


private theorem slot_append (b : Layout.Bits) (d : Int) (t : Scan.Block) (k : Nat) :
    Layout.records H p b d t k = Layout.records H p b d [] k ++ t := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Layout.records,ih]

private theorem pairs_append (l r : Scan.Block) : pairs (l ++ r) = pairs l ++ pairs r := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> simp [pairs,ih]

variable (q : Nat) (base : Int) (x : Tape)

/-- The k remaining predecessor slots are traversed in descending order. -/
theorem eval_records (d : Int) (k : Nat) :
    eval x (startAt q base d + 2 * ((q:Int)-k)) (R.records H p i d k) =
      (pairs (Layout.records H p (decode q base x) d [] k)).map (entry R.N R.M i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let j := upperIndex q base k d
    have h : startAt q base d + 2 * ((q:Int)-((k+1:Nat):Int)) = j := by
      unfold j upperIndex; omega
    rw [records, h, eval, eval, show j + 1 + 1 = startAt q base d + 2*((q:Int)-k) by
      unfold j upperIndex; omega, ih, Layout.records]
    simp only [decode,recordCell,dummy,constant,j]
    by_cases h : Layout.legal H p k d ∧ x (upperIndex q base k d) = true <;>
      simp only [h,ite_false] <;> rfl

theorem eval_body (k : Nat) (hk : k ≤ q) :
    eval x (startAt q base ((q:Int)-k)) (R.body H p i q k) =
      (pairs (Layout.body H p (decode q base x) q k)).map (entry R.N R.M i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let d := (q:Int)-(k+1:Int)
    have hrec := R.eval_records H p i q base x d q
    rw [Int.sub_self,Int.mul_zero,Int.add_zero] at hrec
    have hd : max d 0 = d := by unfold d; omega
    have hn : startAt q base d + ((2*q:Nat) : Int) + 1 + 1 =
        startAt q base ((q:Int)-k) := by
      simp only [startAt,d,Int.natCast_mul,Int.cast_ofNat_Int]
      grind only
    have hcopy : startAt q base d + ((2*q:Nat):Int) + 1 = lowerIndex q base d := by
      simp [lowerIndex]
    simp only [body,Layout.body,Int.natCast_add,Int.cast_ofNat_Int]
    unfold d at hd hcopy
    rw [eval_append, records_len, hrec, eval, eval, hn, ih (by omega)]
    conv => rhs; rw [slot_append H p, pairs_append,List.map_append]
    simp only [dummy,constant,copyCell,decode,hd,hcopy]
    by_cases h : x (lowerIndex q base ((q:Int)-(k+1:Int))) = true <;>
      simp only [h,ite_true] <;> rfl

theorem eval_block :
    eval x base (R.block H p i q) =
      opening R.N R.M i ::
        (pad (Layout.block H p (decode q base x) q)).map (entry R.N R.M i) := by
  have h := R.eval_body H p i q base x q (Nat.le_refl q)
  rw [Int.sub_self,show startAt q base 0 = base+1+1 by simp [startAt]; omega] at h
  rw [block,eval,eval,h]
  rfl

theorem eval_cells (n : Nat) :
    eval x base (R.cells H q p n) =
      flat R.N R.M ((Layout.layout H q p (unpackFrom q x n base)).map pad) := by
  induction n generalizing p base with
  | zero => rfl
  | succ n ih =>
    rw [cells,eval_append,block_len,eval_block,ih,unpackFrom,Layout.layout,
      List.map_cons,flat,List.length_map,Layout.layout_length,unpack_length]
    rfl

end Params


/-- For nonchannels return an inert zero slot. -/
def lookup (cs : List Cell) (j : Int) : Cell :=
  cs[(j - 1).toNat]?.getD (constant ⟨0,0,0⟩)

theorem eval_at (x : Tape) (base : Int) (cs : List Cell) (k : Nat)
    (hk : k < cs.length) :
    (eval x base cs)[k]'(by rw [eval_length]; exact hk) =
      cs[k].eval (x (base + k)) := by
  induction cs generalizing base k with
  | nil => simp at hk
  | cons c cs ih =>
    cases k with
    | zero => simp [eval]
    | succ k =>
      simp only [eval,List.getElem_cons_succ]
      rw [ih _ k (by simpa using hk)]
      rw [show base + 1 + (k:Int) = base + (↑(k+1 : Nat):Int) by omega]

theorem indexed (x : Tape) (cs : List Cell) :
    (Score.indices cs.length).map (fun j => (lookup cs j).eval (x j)) = eval x 1 cs := by
  unfold Score.indices
  apply List.ext_getElem
  · simp [eval_length]
  · intro k hk hk'
    have h : k < cs.length := by simpa using hk
    rw [eval_at x 1 cs k h]
    simp [lookup,List.getElem?_eq_getElem h,Int.add_comm]

variable (H : Words.Digraph) [DecidableRel H] (q n : Nat)

def params : Params where
  N := n+1
  M := 6*q*(Layout.count q n+1)
  nonnegN := by omega
  nonnegM := Int.mul_nonneg (by omega) (by have := count_two q n; omega)

def table := (params q n).cells H q none n

theorem table_length : ((table H q n).length : Int) = Layout.count q n :=
  Params.cells_len _ _ _ _ _

theorem table_labels (x : Tape) :
    eval x 1 (table H q n) = Layout.labels H q (unpack q n x) := by
  unfold table Layout.labels unpack
  rw [Params.eval_cells, unpack_length]
  rfl

end Mobile.Compile
