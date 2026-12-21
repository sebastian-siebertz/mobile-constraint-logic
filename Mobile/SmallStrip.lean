module
public import Mobile.BoardExpand
public import Mobile.Pendant
public import Mobile.SmallWidth
public import Mobile.BoardGeometry
public import Mobile.BoardCoordinates

/-! # The finite subdivided board and its five-slot decomposition -/
@[expose] public section
noncomputable section
namespace Mobile
open Sum

namespace Stretch
variable {V E : Type} (G : Board V E)

abbrev Mid := {p : E × ℤ // 0 < p.2 ∧ p.2 < size G p.1}

def midEquiv : Mid G ≃ (Σ e, Fin ((size G e - 1).toNat)) where
  toFun p := ⟨p.val.1,⟨(p.val.2 - 1).toNat,by have := p.property; omega⟩⟩
  invFun q := ⟨(q.1,q.2.val + (1:ℤ)),by have := q.2.isLt; simp only; omega⟩
  left_inv p := by
    have := p.property
    apply Subtype.ext; refine Prod.ext rfl ?_; simp only; omega
  right_inv := by
    rintro ⟨e,i⟩
    simp

def edgeEquiv : F G ≃ (Σ e, Fin ((size G e).toNat)) where
  toFun p := ⟨p.val.1,⟨p.val.2.toNat,by have := p.property; omega⟩⟩
  invFun q := ⟨(q.1,(q.2.val:ℤ)),by have := q.2.isLt; simp only; omega⟩
  left_inv p := by
    have := p.property
    apply Subtype.ext; refine Prod.ext rfl ?_; simp only; omega
  right_inv := by
    rintro ⟨e,i⟩
    simp

variable [Fintype E]

instance : Fintype (Mid G) := Fintype.ofEquiv _ (midEquiv G).symm
instance : Fintype (F G) := Fintype.ofEquiv _ (edgeEquiv G).symm

theorem edge_count : Fintype.card (F G) = ∑ e, (size G e).toNat := by
  rw [Fintype.card_congr (edgeEquiv G)]
  simp [Fintype.card_sigma]

theorem vertex_count [Fintype V] :
    Fintype.card (W G) = Fintype.card V + ∑ e, (size G e - 1).toNat := by
  change Fintype.card (V ⊕ Mid G) = _
  rw [Fintype.card_sum,Fintype.card_congr (midEquiv G)]
  simp [Fintype.card_sigma]

end Stretch

namespace Physical.SmallStrip
open SmallWidth SmallWidth.Local SmallWidth.Node Width.R
open Strip (row block kind joint decodeBase decodeJoint)
open Stretch (size place)
variable {S : Score.Program} {D : ℤ}

def one (S : Score.Program) : V S :=
  ⟨(1,0), by have := S.scan.length; simp [Physical.Allowed]; omega⟩

variable (large : Large S D) (Q : Bool → ℕ) (hq : ∀ i, 2 ≤ Q i)
abbrev enlarged := Pendant.board (board S D large) (one S) Q hq
abbrev small := Stretch.stretch (enlarged large Q hq)

theorem proper : Stretch.Proper (enlarged large Q hq) := by
  constructor
  · rintro (f|i)
    · have h := price_bound large f true
      have l := price_bound large f false
      obtain ⟨B,hB,hD,_⟩ := large
      have := Int.mul_nonneg (show 0 ≤ (S.length:ℤ)+1 by omega) hB
      simp only [size,enlarged,Pendant.board,Pendant.cost,board]
      omega
    · have := hq i
      simp [size,enlarged,Pendant.board,Pendant.cost]
      omega
  · rintro (f|i) <;> simp [enlarged,Pendant.board,Pendant.port,board,port,Subtype.ext_iff]
    intro eq; have h := congrArg Prod.snd eq; simp at h

def budgets (S : Score.Program) (D : ℤ) (bits : Bool → Zigzag.Bits) (i : Bool) :=
  (init S D (bits i)).q

include large in
theorem budgets_ok (bits : Bool → Zigzag.Bits) (i : Bool) :
    2 ≤ budgets S D bits i := by
  have := large.pos
  have := init_q large (bits i)
  have := init_cash large (bits i)
  unfold budgets; omega

theorem augmented_walk (bits : Bool → Zigzag.Bits) :
    (enlarged large (budgets S D bits) (budgets_ok large bits)).Walk
      (Pendant.start (init S D (bits false)).h false)
      (Pendant.start (init S D (bits true)).h true) ↔
    (board S D large).Walk (init S D (bits false)) (init S D (bits true)) :=
  Pendant.walk_iff _ _ _ _ _ _ (init_available large _) (init_available large _)

abbrev Input := enlarged large Q hq
abbrev Site := Stretch.W (Input large Q hq)

def count (f : E S) := (size (Input large Q hq) (inl f) - 1).toNat

open scoped Classical in
def profile : Profile := fun i j =>
  if h : EdgeAt S (decodeJoint i j) then count large Q hq ⟨_,h⟩ else 0

def bound := 12*D + Q true + Q false

theorem profile_ok (i : ℤ) : Bounded (bound (D := D) Q) (profile large Q hq i) := by
  intro j
  unfold profile bound
  split
  · rename_i h
    have := price_bound large ⟨_,h⟩ true
    have := price_bound large ⟨_,h⟩ false
    simp only [count,size,Input,enlarged,Pendant.board,Pendant.cost,board]
    omega
  · have := large.pos; omega

theorem decode_edge (f : E S) :
    decodeJoint (block f.val) (joint f.val.2) = f.val := by
  rcases f with ⟨⟨i,d⟩,h⟩
  rcases Strip.joints h with rfl|rfl|rfl|rfl|rfl <;> simp [decodeJoint,block,joint]

theorem profile_read (f : E S) :
    profile large Q hq (block f.val) (joint f.val.2) = count large Q hq f := by
  unfold profile
  rw [decode_edge,dite_eq_left f.property]

def orig (x : Pair) : Node :=
  rename (row x) (base (Width.role (kind x.2)))

def label : Site large Q hq → Node
  | inl (inl x) => orig x.val
  | inl (inr (s,b)) => own 0 (leaf s (if b then 0 else Q s - 1))
  | inr ⟨(inl f,i),_⟩ => own (block f.val) (site (joint f.val.2) (i-1).toNat)
  | inr ⟨(inr s,i),_⟩ => own 0 (leaf s ((Q s:ℤ)-1-i).toNat)

def unpack : Node → Pair ⊕ (Pair × ℕ) ⊕ (Bool × ℕ)
  | T n => inl (n,0)
  | own n (base r) => inl (decodeBase n r)
  | own n (site j i) => inr (inl (decodeJoint n j,i))
  | own _ (leaf s i) => inr (inr (s,i))

theorem unpack_orig (x : V S) : unpack (orig x.val) = inl x.val := by
  rcases x with ⟨⟨i,d⟩,h⟩
  rcases Strip.levels h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [orig,unpack,row,kind,rename,Width.role,decodeBase]

theorem pendant_size (s : Bool) : size (Input large Q hq) (inr s) = (Q s:ℤ)-1 := by
  simp [size,Input,enlarged,Pendant.board,Pendant.cost]
  omega

theorem inj : Function.Injective (label large Q hq) := by
  rintro ((x|⟨s,b⟩)|⟨⟨f|s,i⟩,hi⟩) ((y|⟨t,c⟩)|⟨⟨g|t,j⟩,hj⟩) eq <;>
    have h := congrArg unpack eq <;>
    simp only [label,unpack_orig] at h <;>
    simp only [unpack,decode_edge,inl.injEq,inr.injEq,
      Prod.mk.injEq,reduceCtorEq] at h
  · rw [Subtype.ext h]
  · obtain ⟨rfl,h⟩ := h
    have := hq s
    cases b <;> cases c <;> simp at h ⊢ <;> omega
  · obtain ⟨rfl,h⟩ := h
    simp only [pendant_size] at hj
    cases b <;> simp only [ite_true,ite_false,Bool.false_eq_true] at h <;> omega
  · obtain ⟨h,k⟩ := h
    have e : f = g := Subtype.ext h
    have : i = j := by omega
    subst g j
    rfl
  · obtain ⟨rfl,h⟩ := h
    simp only [pendant_size] at hi
    cases c <;> simp only [ite_true,ite_false,Bool.false_eq_true] at h <;> omega
  · obtain ⟨rfl,h⟩ := h
    simp only [pendant_size] at hi hj
    have : i = j := by omega
    subst j; rfl

include large in
theorem qBound (s : Bool) : (Q s:ℤ) < bound (D := D) Q := by
  have := large.pos; unfold bound; cases s <;> omega

theorem vertices (x : Site large Q hq) :
    ∃ n l, SmallWidth.Allowed (bound (D := D) Q) (profile large Q hq n) l ∧
      rename n l = label large Q hq x := by
  rcases x with ((x|⟨s,b⟩)|⟨⟨f|s,i⟩,hi⟩)
  · exact ⟨_,base _,trivial,rfl⟩
  · have := qBound large Q s
    exact ⟨0,leaf s (if b then 0 else Q s - 1),by simp [SmallWidth.Allowed]; split <;> omega,rfl⟩
  · refine ⟨block f.val,site (joint f.val.2) (i-1).toNat,?_,rfl⟩
    simp only [SmallWidth.Allowed,profile_read,count]; simp only at hi; omega
  · have := qBound large Q s
    simp only [pendant_size] at hi
    exact ⟨0,leaf s ((Q s:ℤ)-1-i).toNat,by simp [SmallWidth.Allowed]; omega,rfl⟩

theorem left (f : E S) : orig (port S f false).val =
    rename (block f.val) (base (source (joint f.val.2))) := by
  rcases f with ⟨⟨i,d⟩,h⟩
  rcases Strip.joints h with rfl|rfl|rfl|rfl|rfl <;>
    simp [port,orig,row,block,kind,joint,Width.role,rename,source]

theorem right (f : E S) : orig (port S f true).val =
    rename (block f.val) (base (target (joint f.val.2))) := by
  rcases f with ⟨⟨i,d⟩,h⟩
  rcases Strip.joints h with rfl|rfl|rfl|rfl|rfl <;>
    simp [port,orig,row,block,kind,joint,Width.role,rename,target]

abbrev along := StripEdge (bound (D := D) Q) (profile large Q hq)

theorem weighted (f : E S) {i : ℤ} (lo : 0 ≤ i) (hi : i < size (Input large Q hq) (inl f)) :
    along large Q hq (label large Q hq (place (Input large Q hq) (inl f) i))
      (label large Q hq (place (Input large Q hq) (inl f) (i+1))) := by
  have n := profile_read large Q hq f
  unfold count at n
  let j := joint f.val.2
  have l : label large Q hq (inl ((Input large Q hq).port (inl f) false)) =
      rename (block f.val) (base (source j)) := left f
  have r : label large Q hq (inl ((Input large Q hq).port (inl f) true)) =
      rename (block f.val) (base (target j)) := right f
  by_cases a : 0 < i
  · rw [place,dite_eq_left ⟨a,hi⟩]
    by_cases b : i+1 < size (Input large Q hq) (inl f)
    · rw [place,dite_eq_left ⟨by omega,b⟩]
      have h : (i+1-1).toNat = (i-1).toNat+1 := by omega
      simp only [label,h]
      exact ⟨block f.val,_,_,.line (joint f.val.2) (i-1).toNat (by omega),rfl,rfl⟩
    · have h : i+1 = size (Input large Q hq) (inl f) := by omega
      rw [place,dite_eq_right (by omega),decide_eq_true h,r]
      exact ⟨block f.val,_,_,.last (joint f.val.2) (i-1).toNat (by omega),rfl,rfl⟩
  · rw [place,dite_eq_right (by omega),decide_eq_false (ne_of_lt hi),l]
    by_cases b : i+1 < size (Input large Q hq) (inl f)
    · rw [place,dite_eq_left ⟨by omega,b⟩]
      simp only [label,show (i+1-1).toNat = 0 by omega]
      exact ⟨block f.val,_,_,.first (joint f.val.2) (by omega),rfl,rfl⟩
    · have h : i+1 = size (Input large Q hq) (inl f) := by omega
      rw [place,dite_eq_right (by omega),decide_eq_true h,r]
      exact ⟨block f.val,_,_,.direct (joint f.val.2) (by omega),rfl,rfl⟩

theorem on_pendant (s : Bool) {i : ℤ} (lo : 0 ≤ i) (hi : i ≤ size (Input large Q hq) (inr s)) :
    label large Q hq (place (Input large Q hq) (inr s) i) =
      own 0 (leaf s ((Q s:ℤ)-1-i).toNat) := by
  unfold place
  split
  · rfl
  · rw [pendant_size] at hi
    have := hq s
    by_cases h : i = size (Input large Q hq) (inr s)
    · rw [decide_eq_true h]
      rw [pendant_size] at h
      rw [show ((Q s:ℤ)-1-i).toNat = 0 by omega]
      rfl
    · rw [decide_eq_false h]
      rw [pendant_size] at *
      rw [show ((Q s:ℤ)-1-i).toNat = Q s - 1 by omega]
      rfl

theorem pendant (s : Bool) {i : ℤ} (lo : 0 ≤ i) (hi : i < size (Input large Q hq) (inr s)) :
    along large Q hq (label large Q hq (place (Input large Q hq) (inr s) (i+1)))
      (label large Q hq (place (Input large Q hq) (inr s) i)) := by
  rw [on_pendant large Q hq s (by omega) (by omega),on_pendant large Q hq s lo (by omega)]
  rw [pendant_size] at hi
  have := qBound large Q s
  rw [show ((Q s:ℤ)-1-i).toNat = ((Q s:ℤ)-1-(i+1)).toNat+1 by omega]
  exact ⟨0,_,_,.step _ _ (by omega),rfl,rfl⟩

theorem ordinary {x y : Pair} (h : Physical.Link x y) :
    along large Q hq (orig x) (orig y) := by
  cases h with
  | zig i =>
    exact ⟨i,_,_,.zig,by simp [orig,kind,Width.role,row,rename],
      by simp [orig,kind,Width.role,row,rename]⟩
  | match0 j => exact ⟨j-1,_,_,.match0,rfl,by simp [orig,kind,Width.role,row,rename]; omega⟩
  | match1 j => exact ⟨j-1,_,_,.match1,rfl,by simp [orig,kind,Width.role,row,rename]; omega⟩
  | write0 j => exact ⟨j-1,_,_,.write0,rfl,by simp [orig,kind,Width.role,row,rename]; omega⟩
  | write1 j => exact ⟨j-1,_,_,.write1,rfl,by simp [orig,kind,Width.role,row,rename]; omega⟩

theorem edges (u v : Site large Q hq) (h : (small large Q hq).underlying u v) :
    along large Q hq (label large Q hq u) (label large Q hq v) ∨
    along large Q hq (label large Q hq v) (label large Q hq u) := by
  rcases h with ⟨x,y,rfl,rfl,h⟩ | ⟨⟨⟨f|s,i⟩,ok⟩,b,rfl,rfl⟩
  · cases h with
    | plain a => exact Or.imp (ordinary large Q hq) (ordinary large Q hq) a
    | out i => exact .inl ⟨0,_,_,.root i,rfl,rfl⟩
    | back i => exact .inr ⟨0,_,_,.root i,rfl,rfl⟩
  · have t := weighted large Q hq f (i := i) ok.1 ok.2
    cases b <;> simp only [small,Stretch.stretch,Stretch.endPos,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_true,ite_false,Int.add_zero]
    · exact .inl t
    · exact .inr t
  · have t := pendant large Q hq s (i := i) ok.1 ok.2
    cases b <;> simp only [small,Stretch.stretch,Stretch.endPos,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_true,ite_false,Int.add_zero]
    · exact .inr t
    · exact .inl t

theorem pathwidth_four [Fintype (V S)] [Fintype (E S)] :
    Nonempty (Width.Decomposition (small large Q hq).underlying 4) :=
  SmallWidth.pathwidth_four (by have := large.pos; unfold bound; omega)
    (profile_ok large Q hq) _ _ (inj large Q hq) (vertices large Q hq) (edges large Q hq)

end Physical.SmallStrip
end Mobile
