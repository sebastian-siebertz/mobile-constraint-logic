module
public import Mobile.Decomposition
public import Mobile.BoardBase
public import Mobile.RoutineBase
public import Mobile.Scale

/-! # The assembled graph embeds in the six-slot strip -/
@[expose] public section
noncomputable section
namespace Mobile.Physical.Strip
open Width Width.K Width.J Width.Local Width.Node Sum
open Board.Build (Core InLock CapL CapR embed portId)
variable {S : Score.Program} {D : ℤ} {large : Large S D} {A P : ℕ}

abbrev Site (large : Large S D) (A P : ℕ) := Board.Build.Node (board S D large) A P

def row (x : Pair) : ℤ := if x.2 < 0 then x.1-2 else if x.2 = 0 then x.1-1 else x.1

def kind (d : ℤ) := if d = -2 then left1 else if d = -1 then left0 else
  if d = 0 then center else if d = 1 then right0 else if d = 2 then write else right1

def line (x : Pair) : ℕ → Node
  | 0 => rename (row x) (base (role (kind x.2)))
  | i+1 => own (row x) (leaf (kind x.2) i)

def block (x : Pair) := if x.2 < 0 then x.1-2 else x.1

def joint (d : ℤ) := if d = -2 then rev else if d = -1 then e else
  if d = 0 then a else if d = 1 then b else c

def label : Site large A P → Node
  | inl (x,i) => line x.val i.val
  | inr ⟨f,v⟩ => own (block f.val) (lock (joint f.val.2) v.val)

def decodeBase (i : ℤ) : R → Pair
  | .prev => (i,0)
  | .keep => (i+1,0)
  | .next => (i+2,0)
  | .l1 => (i+2,-2)
  | .l0 => (i+2,-1)
  | .r0 => (i,1)
  | .p0 => (i,2)
  | .r1 => (i,3)

def decodeJoint (i : ℤ) : J → Pair
  | rev => (i+2,-2)
  | e => (i+2,-1)
  | a => (i,0)
  | b => (i,1)
  | c => (i,2)

def decode : Node → (Pair × ℕ) ⊕ (Pair × Interlock.V)
  | T i => inl ((i,0),0)
  | own i (base r) => inl (decodeBase i r,0)
  | own i (leaf k j) => inl (decodeBase i (role k),j+1)
  | own i (lock j p) => inr (decodeJoint i j,p)

theorem levels {i d} (h : Physical.Allowed S (i,d)) :
    d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by
  unfold Physical.Allowed at h; omega

theorem joints {i d} (h : EdgeAt S (i,d)) :
    d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 := by
  simp only [EdgeAt,Physical.Allowed] at h; omega

theorem read_line (x : V S) (n : ℕ) : decode (line x.val n) = inl (x.val,n) := by
  rcases x with ⟨⟨i,d⟩,h⟩
  rcases levels h with rfl|rfl|rfl|rfl|rfl|rfl <;> cases n <;>
    simp [line,row,kind,role,rename,decode,decodeBase]

theorem read_lock (f : E S) (p : Interlock.V) :
    decode (own (block f.val) (lock (joint f.val.2) p)) = inr (f.val,p) := by
  rcases f with ⟨⟨i,d⟩,h⟩
  rcases joints h with rfl|rfl|rfl|rfl|rfl <;>
    simp [block,joint,decode,decodeJoint]

theorem inj : Function.Injective (label (large := large) (A := A) (P := P)) := by
  rintro (⟨x,i⟩|⟨f,p⟩) (⟨y,j⟩|⟨g,q⟩) h <;>
    have t := congrArg decode h <;> simp only [label,read_line,read_lock] at t
  · simp only [inl.injEq,Prod.mk.injEq] at t
    rw [Subtype.ext t.1, Fin.ext t.2]
  · contradiction
  · contradiction
  · simp only [inr.injEq,Prod.mk.injEq] at t
    obtain rfl : f = g := Subtype.ext t.1
    rw [Subtype.ext t.2]

theorem port_label (f : E S) (r : Bool) :
    line (port S f r).val 0 =
      rename (block f.val) (attach (joint f.val.2) (Board.side r)) := by
  rcases f with ⟨⟨i,d⟩,h⟩
  rcases joints h with rfl|rfl|rfl|rfl|rfl <;> cases r <;>
    simp [port,line,block,joint,row,kind,role,rename,attach,fromR,toR,Board.side]

theorem embedded (hp : 0 < P) (f : E S) {p : Interlock.V}
    (inP : InLock (board S D large) A f p) :
    label (embed (board S D large) A P hp f p) =
      rename (block f.val) (attach (joint f.val.2) p) := by
  rcases Board.Build.interior_or_side inP with c|⟨r,rfl⟩
  · have eq := Board.Build.embed_core (board S D large) A P hp f ⟨p,inP,c⟩
    rw [show embed (board S D large) A P hp f p = _ from eq]
    cases p <;> first | rfl | simp [Interlock.interior] at c
  · rw [Board.Build.embed_side]
    exact port_label f r

variable {M : ℤ}

theorem ordinary {x y : Pair} (h : Physical.Link x y) :
    StripEdge M (line x 0) (line y 0) := by
  cases h with
  | zig i => exact ⟨i,_,_,.zig,by simp [line,kind,role,row,rename],by simp [line,kind,role,row,rename]⟩
  | match0 j => exact ⟨j-1,_,_,.match0,rfl,by simp [line,kind,role,row,rename]; omega⟩
  | match1 j => exact ⟨j-1,_,_,.match1,rfl,by simp [line,kind,role,row,rename]; omega⟩
  | write0 j => exact ⟨j-1,_,_,.write0,rfl,by simp [line,kind,role,row,rename]; omega⟩
  | write1 j => exact ⟨j-1,_,_,.write1,rfl,by simp [line,kind,role,row,rename]; omega⟩

theorem private_edge (x : Pair) (i : ℕ) (bound : (i : ℤ) < M) :
    StripEdge M (line x i) (line x (i+1)) := by
  cases i with
  | zero => exact ⟨row x,_,_,.root (kind x.2),rfl,rfl⟩
  | succ i => exact ⟨row x,_,_,.step (kind x.2) i (by omega),rfl,rfl⟩

def Fits (large : Large S D) (A : ℕ) (M : ℤ) :=
  ∀ f r, (6 : ℤ) * ↑(Interlock.len (CapL (board S D large) A f)
    (CapR (board S D large) A f) r) ≤ M

theorem interior_fit (bound : Fits large A M) (f : E S) {p : Interlock.V}
    (inside : InLock (board S D large) A f p) (c : Interlock.interior p = 1) :
    internal M p := by
  cases p <;> simp [internal,Interlock.interior,InLock,Interlock.Inside] at *
  rename_i r i
  have := bound f r
  omega

theorem fit (bound : Fits large A M) (f : E S) {p : Interlock.V}
    (inside : InLock (board S D large) A f p) : valid M p := by
  rcases Board.Build.interior_or_side inside with c|⟨b,rfl⟩
  · exact .inl (interior_fit bound f inside c)
  · cases b <;> simp [valid,Board.side]

theorem edges (hp : 0 < P) (bound : Fits large A M) (path : 2*(P:ℤ) ≤ M)
    (u v : Site large A P) (h : Board.Build.Link (board S D large) A P hp u v) :
    StripEdge M (label u) (label v) ∨ StripEdge M (label v) (label u) := by
  cases h with
  | path w i j step =>
    simp only [label]
    rcases step with a|a
    · rw [← a]; exact .inl (private_edge _ _ (by omega))
    · rw [← a]; exact .inr (private_edge _ _ (by omega))
  | plain w z _ adj => exact Or.imp ordinary ordinary adj
  | lock f p q ip iq ad _ =>
    rw [embedded hp f ip,embedded hp f iq]
    rcases ad with u|u
    · exact .inl ⟨_,_,_,.weighted _ _ _ (fit bound f ip) (fit bound f iq) u,rfl,rfl⟩
    · exact .inr ⟨_,_,_,.weighted _ _ _ (fit bound f iq) (fit bound f ip) u,rfl,rfl⟩

theorem vertices (bound : Fits large A M) (path : 2*(P:ℤ) ≤ M) (u : Site large A P) :
    ∃ n l, Width.Allowed M l ∧ rename n l = label u := by
  rcases u with ⟨x,⟨_|i,r⟩⟩|⟨f,p⟩
  · exact ⟨row x.val,base (role (kind x.val.2)),trivial,rfl⟩
  · exact ⟨row x.val,leaf (kind x.val.2) i,show (i:ℤ) < M by omega,rfl⟩
  · exact ⟨block f.val,lock (joint f.val.2) p.val,
      interior_fit bound f p.property.1 p.property.2,rfl⟩

theorem width [Fintype (V S)] [Fintype (E S)] (large : Large S D) (A : ℕ) (hp : 0 < P) :
    Nonempty (Decomposition (Board.Build.graph (board S D large) A P hp).edge 5) := by
  let M := 8+2*(P:ℤ)+6*((A:ℤ)+6*D)
  have := large.pos
  have b : Fits large A M := by
    intro f r
    have := price_bound large f true
    have := price_bound large f false
    cases r <;> simp only [Interlock.len,CapL,CapR,board,M] <;> omega
  have k : 2*(P:ℤ) ≤ M := by unfold M; omega
  exact pathwidth_five (show 8 ≤ M by unfold M; omega) _ label inj
    (vertices b k) (edges hp b k)

end Mobile.Physical.Strip
