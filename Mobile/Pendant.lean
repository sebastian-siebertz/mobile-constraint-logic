module
public import Mobile.Model

/-! # Two pendant edges for unit initial and final budgets

Before subdivision compress each pendant path to an edge with costs
(1,Q). Its root has one ordinary neighbour in the original board. On
return to a leaf the projection credits back the Q-1 units lost along
the edge. This makes every step outside the board stationary under the
projection, even if a walk repeatedly visits the pendants.
-/
@[expose] public section
namespace Mobile.Pendant
open Sum
variable {V E : Type}

abbrev W (V : Type) := V ⊕ (Bool × Bool)
abbrev F (E : Type) := E ⊕ Bool

variable (G : Board V E) (x : V) (Q : Bool → ℕ) (hq : ∀ i, 2 ≤ Q i)

inductive Link : W V → W V → Prop
  | plain {u v} : G.adj u v → Link (inl u) (inl v)
  | out (i : Bool) : Link (inl x) (inr (i,true))
  | back (i : Bool) : Link (inr (i,true)) (inl x)

def port : F E → Bool → W V
  | inl e, b => inl (G.port e b)
  | inr i, b => inr (i,b)

def cost : F E → Bool → ℕ
  | inl e, b => G.cost e b
  | inr i, b => if b then Q i else 1

include hq in
def board : Board (W V) (F E) where
  adj := Link G x
  symm f := by
    cases f with
    | plain a => exact .plain (G.symm a)
    | out i => exact .back i
    | back i => exact .out i
  port := port G
  cost := cost G Q
  positive e b := by
    cases e with
    | inl e => exact G.positive e b
    | inr i => have := hq i; cases b <;> simp [cost]; omega

def aim (h : E → Bool) (f : Bool → Bool) : F E → Bool := Sum.elim h f

def start (h : E → Bool) (i : Bool) : State (W V) (F E) :=
  ⟨aim h (fun j => j != i),inr (i,false),1⟩

def enter (s : State V E) : State (W V) (F E) :=
  ⟨aim s.h (fun _ => true),inl s.v,s.q⟩

def project (s : State (W V) (F E)) : State V E :=
  ⟨fun e => s.h (inl e),Sum.elim id (fun _ => x) s.v,
    match s.v with
    | inr (i,false) => s.q + Q i - 1
    | _ => s.q⟩

theorem project_start (h : E → Bool) (i : Bool) :
    project x Q (start h i) = ⟨h,x,Q i⟩ := by
  simp [project,start,aim]

theorem original {h : F E → Bool} {v : V} :
    (board G x Q hq).Available h (inl v) ↔ G.Available (fun e => h (inl e)) v := by
  constructor
  · intro a e b r
    exact a (inl e) b (congrArg inl r)
  · rintro a (e|i) b eq
    · exact a e b (inl.inj eq)
    · contradiction

theorem leaf {h : F E → Bool} {i b : Bool} (a : h (inr i) = b) :
    (board G x Q hq).Available h (inr (i,b)) := by
  rintro (e|j) c eq
  · contradiction
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (inr.inj eq)
    exact a

theorem liftStep {s t : State V E} (p : G.Step s t) :
    (board G x Q hq).Step (enter s) (enter t) := by
  cases p with
  | plain a =>
    exact .plain ⟨(original G x Q hq).mpr a.1,(original G x Q hq).mpr a.2.1,
      .plain a.2.2⟩
  | turn e a n u v b c =>
    refine .turn (inl e) ?_ n ((original G x Q hq).mpr u)
      ((original G x Q hq).mpr v) b c
    rintro (f|j) ne
    · exact a f (fun p => ne (congrArg inl p))
    · rfl

theorem enter_walk {s t : State V E} (p : G.Walk s t) :
    (board G x Q hq).Walk (enter s) (enter t) := by
  induction p with
  | refl => exact .refl
  | tail _ a ih => exact ih.tail (liftStep G x Q hq a)

theorem projectStep {s t : State (W V) (F E)} (p : (board G x Q hq).Step s t) :
    G.Walk (project x Q s) (project x Q t) := by
  cases p with
  | plain a =>
    obtain ⟨av,bv,adj⟩ := a
    cases adj with
    | plain f =>
      exact .single (.plain ⟨(original G x Q hq).mp av,(original G x Q hq).mp bv,f⟩)
    | out | back => exact .refl
  | @turn h k q r e a n u v b c =>
    cases e with
    | inl e =>
      refine .single (.turn e ?_ n ((original G x Q hq).mp u)
        ((original G x Q hq).mp v) b c)
      exact fun f ne => a (inl f) (fun p => ne (inl.inj p))
    | inr i =>
      have same : (fun e => h (inl e)) = fun e => k (inl e) :=
        funext fun e => a (inl e) (by simp)
      suffices eq : project x Q ⟨h,inr (i,h (inr i)),q⟩ =
          project x Q ⟨k,inr (i,k (inr i)),r⟩ from eq ▸ Relation.ReflTransGen.refl
      simp only [board,cost] at c
      simp only [project,Sum.elim_inr,same]
      cases l : h (inr i) <;> cases m : k (inr i) <;> simp [l,m] at n c ⊢ <;> omega

theorem project_walk {s t : State (W V) (F E)} (p : (board G x Q hq).Walk s t) :
    G.Walk (project x Q s) (project x Q t) := by
  induction p with
  | refl => exact .refl
  | tail _ a ih => exact ih.trans (projectStep G x Q hq a)

theorem supply (h : E → Bool) (a : G.Available h x) (i : Bool) :
    (board G x Q hq).Walk (start h i) (enter ⟨h,x,Q i⟩) := by
  let s : State (W V) (F E) := ⟨aim h (fun _ => true),inr (i,true),Q i⟩
  have t : (board G x Q hq).Step (start h i) s := by
    let j : F E := inr i
    have old : (start (V := V) h i).h j = false := by simp [start,j,aim]
    have new : s.h j = true := rfl
    have l := leaf G x Q hq old
    have r := leaf G x Q hq new
    have off : Board.AgreesOff j (start (V := V) h i).h s.h := by
      rintro (e|k) ne
      · rfl
      · simp [j] at ne
        simp [start,s,aim,ne]
    have turn := Board.Step.turn (G := board G x Q hq) (h := (start (V := V) h i).h) (k := s.h)
      (q := 1) (r := Q i) j off
    rw [old,new] at turn
    exact turn (by decide) l r (Nat.le_refl 1) (Nat.add_comm ..)
  exact (Relation.ReflTransGen.single t).tail
    (.plain ⟨leaf G x Q hq (h := s.h) (i := i) rfl,(original G x Q hq).mpr a,.back i⟩)

theorem walk_iff (h k : E → Bool) (a : G.Available h x) (b : G.Available k x) :
    (board G x Q hq).Walk (start h false) (start k true) ↔
      G.Walk ⟨h,x,Q false⟩ ⟨k,x,Q true⟩ := by
  constructor
  · intro w
    simpa only [project_start] using project_walk G x Q hq w
  · intro w
    have r := supply G x Q hq k b true
    apply ((supply G x Q hq h a false).trans (enter_walk G x Q hq w)).trans
    clear w
    generalize enter (V := V) (E := E) ⟨k,x,Q true⟩ = t at *
    induction r with
    | refl => exact .refl
    | tail _ p ih => exact ih.head ((board G x Q hq).reversible p)

end Mobile.Pendant
