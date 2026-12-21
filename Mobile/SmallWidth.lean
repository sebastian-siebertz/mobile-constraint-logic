module
public import Mobile.Decomposition

@[expose] public section
/-!
# Five slots for the subdivided zigzag (§3.6)

A strip block i processes channel i+1, between Tᵢ and Tᵢ₊₂. Its two
external centres are called prev and next; Tᵢ₊₁ is called keep.
Allow each weighted edge its own number of internal subdivision vertices.
The containing strip has two pendant paths at every middle centre. For
the paper use just the two at T₁ and truncate them to the desired lengths.
Forced channels are obtained by omitting the unused vertices and edges.
All subgraphs may use the same bags restricted to their own vertices.
-/

namespace Mobile.SmallWidth
open Width (R J before Decomposition)
open Width.R Width.J

/-- The nonterminal vertices of a replacement path are indexed from 0
to n(j)−1. For the reversed job we go from L₁ to L₀. -/
def source : J → R | a => prev | b => r0 | c => p0 | rev => l1 | e => l0
def target : J → R | a => r0 | b => p0 | c => r1 | rev => l0 | e => next

abbrev Lengths := J → Nat

def Bounded (D : Int) (n : Lengths) := ∀ j, (n j : Int) ≤ D

def start (D : Int) : J → Int
  | a => 0
  | b => 2*D
  | c => 4*D
  | rev => 6*D
  | e => 8*D

def active (D : Int) (n : Lengths) (t : Int) : R → Prop
  | prev => t ≤ 0
  | keep => True
  | next => 8*D + n e ≤ t
  | r0 => n a ≤ t ∧ t ≤ 2*D
  | l0 => 2*D ≤ t ∧ t ≤ 8*D
  | p0 => 2*D + n b ≤ t ∧ t ≤ 6*D-1
  | r1 => 4*D + n c ≤ t ∧ t ≤ 6*D-1
  | l1 => 6*D-1 ≤ t ∧ t ≤ 6*D

def color : R → Nat
  | prev | l1 => 0
  | keep => 1
  | l0 => 2
  | r0 | r1 => 3
  | p0 | next => 4

/-- Two alternating slots suffice during each replacement. During job b
slot 3 becomes free when R₀ disappears, so start with slot 0. During
job c slot 3 must be free on arrival at R₁, so finish with slot 0. -/
def paint (n : Lengths) (i : Nat) : J → Nat
  | a => 2+2*(i%2)
  | b | e => 3*(i%2)
  | c => 3*((n c-1-i)%2)
  | rev => 3+i%2

def early (D : Int) (s : Bool) : Int := if s then -2*D else -4*D

def busy (D : Int) (n : Lengths) (t : Int) (j : J) (i : Nat) :=
  i < n j ∧ start D j + i ≤ t ∧ t ≤ start D j + i + 1

def trail (D t : Int) (s : Bool) (i : Nat) :=
  (i:Int) < D ∧ early D s + i ≤ t ∧ t ≤ early D s + i + 1

inductive Local
  | base (r : R)
  | site (j : J) (i : Nat)
  | leaf (s : Bool) (i : Nat)
open Local

def present (D : Int) (n : Lengths) (t : Int) : Local → Prop
  | base r => active D n t r
  | site j i => busy D n t j i
  | leaf s i => trail D t s i

def track (n : Lengths) : Local → Nat
  | base r => color r
  | site j i => paint n i j
  | leaf _ i => 2+i%2

variable {D t : Int} {n : Lengths} {j k : J} {i i' : Nat} {s : Bool} {r : R}

theorem unique_job (bound : Bounded D n)
    (u : busy D n t j i) (v : busy D n t k i') : j = k := by
  have := bound j
  have := bound k
  cases j <;> cases k <;> simp [busy,start] at * <;> omega

theorem unique_index (u : busy D n t j i) (v : busy D n t j i')
    (col : paint n i j = paint n i' j) : i = i' := by
  unfold busy at *
  cases j <;> simp [paint] at col <;> omega

theorem different₁ (d : 2 ≤ D) (bound : Bounded D n)
    (h : active D n t r) (u : busy D n t j i) : color r ≠ paint n i j := by
  have := bound j
  cases r <;> cases j <;> simp [active,busy,color,paint,start] at * <;> omega

theorem different₂ (d : 2 ≤ D) (h : active D n t r) (v : trail D t s i) :
    color r ≠ 2+i%2 := by
  cases r <;> cases s <;> simp [active,trail,early,color] at * <;> omega

theorem different₃ (d : 2 ≤ D) (u : busy D n t j i) (v : trail D t s i') : False := by
  cases j <;> cases s <;> simp [busy,start,trail,early] at * <;> omega

theorem slots (d : 2 ≤ D) (bound : Bounded D n) {l m}
    (u : present D n t l) (v : present D n t m) (col : track n l = track n m) : l = m := by
  cases l <;> cases m <;> simp only [present,track] at *
  case base.base r r' =>
    cases r <;> cases r' <;> simp [active,color] at * <;> omega
  case base.site => exact (different₁ d bound u v col).elim
  case site.base => exact (different₁ d bound v u col.symm).elim
  case base.leaf => exact (different₂ d u v col).elim
  case leaf.base => exact (different₂ d v u col.symm).elim
  case site.leaf => exact (different₃ d u v).elim
  case leaf.site => exact (different₃ d v u).elim
  case site.site =>
    cases unique_job bound u v
    rw [unique_index u v col]
  case leaf.leaf s i s' i' =>
    cases s <;> cases s' <;> simp [trail,early] at * <;> omega

theorem limit (n : Lengths) (l : Local) : track n l < 5 := by
  cases l with
  | base r => cases r <;> simp [track,color]
  | site j i => cases j <;> simp [track,paint] <;> omega
  | leaf s i => simp [track]; omega

inductive Node
  | T (i : Int)
  | own (i : Int) (l : Local)
open Node

def rename (i : Int) : Local → Node
  | base prev => T i
  | base keep => T (i+1)
  | base next => T (i+2)
  | l => own i l

abbrev Profile := Int → Lengths

def bag (D : Int) (H : Profile) (i t : Int) (z : Node) :=
  ∃ l, rename i l = z ∧ present D (H i) t l

variable {H : Profile}

/-- Local slot injections survive identification of the centres. -/
theorem five_slots (d : 2 ≤ D) (bound : ∀ i, Bounded D (H i)) (m t : Int) :
    ∃ f : {z // bag D H m t z} → Fin 5, ∀ x y, f x = f y → x = y := by
  let L (x : {z // bag D H m t z}) := Classical.choose x.property
  have P (x : {z // bag D H m t z}) :
      rename m (L x) = x.val ∧ present D (H m) t (L x) :=
    Classical.choose_spec x.property
  refine ⟨fun x => ⟨track (H m) (L x),limit ..⟩,?_⟩
  intro x y he
  have eq := slots d (bound m) (P x).2 (P y).2 (congrArg Fin.val he)
  exact Subtype.ext ((P x).1.symm.trans ((congrArg (rename m) eq).trans (P y).1))

theorem center_bag {i z : Int} : bag D H i t (T z) ↔
    (z = i ∧ t ≤ 0) ∨ z = i+1 ∨ (z = i+2 ∧ 8*D + H i e ≤ t) := by
  constructor
  · rintro ⟨l,h,u⟩
    cases l with
    | base r => cases r <;> simp [rename,present,active] at * <;> omega
    | _ => simp [rename] at h
  · rintro (⟨rfl,h⟩|rfl|⟨rfl,h⟩)
    · exact ⟨base prev,rfl,h⟩
    · exact ⟨base keep,rfl,trivial⟩
    · exact ⟨base next,rfl,h⟩

theorem own_bag {i z : Int} {l} : bag D H i t (own z l) ↔
    i = z ∧ rename i l = own i l ∧ present D (H i) t l := by
  constructor
  · rintro ⟨m,h,u⟩
    cases m with
    | base r => cases r <;> simp [rename] at h <;> obtain ⟨rfl,rfl⟩ := h <;> exact ⟨rfl,rfl,u⟩
    | _ => simp [rename] at h; obtain ⟨rfl,rfl⟩ := h; exact ⟨rfl,rfl,u⟩
  · rintro ⟨rfl,h,u⟩
    exact ⟨l,h,u⟩

theorem contiguous {a b c i j k : Int} {z : Node}
    (l : bag D H i a z) (r : bag D H k c z) (ab : before i a j b) (bc : before j b k c) :
    bag D H j b z := by
  unfold before at *
  cases z with
  | T w =>
    simp only [center_bag] at *
    by_cases h : i = j
    · subst j; omega
    · omega
  | own w m =>
    rw [own_bag] at l r ⊢
    have ij : j = i := by omega
    have ik : k = i := by omega
    subst j k
    refine ⟨l.1,l.2.1,?_⟩
    have u := l.2.2
    have v := r.2.2
    cases m with
    | base w => cases w <;> simp [present,active] at * <;> omega
    | leaf => simp [present,trail] at *; omega
    | site => simp [present,busy] at *; omega

def Allowed (D : Int) (n : Lengths) : Local → Prop
  | base _ => True
  | site j i => i < n j
  | leaf _ i => (i:Int) < D

/-- Only one zigzag edge is needed at the start of each block. The
final one is covered at the start of the next (possibly empty) block. -/
inductive Link (D : Int) (n : Lengths) : Local → Local → Prop
  | zig : Link D n (base prev) (base keep)
  | match0 : Link D n (base r0) (base l0)
  | match1 : Link D n (base r1) (base l1)
  | write0 : Link D n (base p0) (base l0)
  | write1 : Link D n (base p0) (base l1)
  | direct (j : J) : n j = 0 → Link D n (base (source j)) (base (target j))
  | first (j : J) : 0 < n j → Link D n (base (source j)) (site j 0)
  | line (j : J) (i : Nat) : i+1 < n j → Link D n (site j i) (site j (i+1))
  | last (j : J) (i : Nat) : i+1 = n j → Link D n (site j i) (base (target j))
  | root (s : Bool) : Link D n (base keep) (leaf s 0)
  | step (s : Bool) (i : Nat) : (i:Int)+1 < D → Link D n (leaf s i) (leaf s (i+1))

theorem initial (d : 2 ≤ D) (bound : Bounded D n) (j : J) :
    active D n (start D j) (source j) := by
  have := bound a
  have := bound b
  cases j <;> simp [active,start,source] <;> omega

theorem terminal (d : 2 ≤ D) (bound : Bounded D n) (j : J) :
    active D n (start D j + n j) (target j) := by
  have := bound j
  cases j <;> simp [active,start,target] at * <;> omega

theorem covered (d : 2 ≤ D) (bound : Bounded D n) {l m} (edge : Link D n l m) :
    ∃ t, present D n t l ∧ present D n t m := by
  have := bound a
  have := bound b
  have := bound c
  cases edge with
  | zig => exact ⟨0,by simp [present,active]⟩
  | match0 => exact ⟨2*D,by simp [present,active]; omega⟩
  | match1 | write0 | write1 => exact ⟨6*D-1,by simp [present,active]; omega⟩
  | direct j h => exact ⟨start D j,initial d bound j,by
      simp only [present]
      simpa [h] using terminal d bound j⟩
  | first j h => exact ⟨start D j,initial d bound j,by simp [present,busy]; omega⟩
  | line j i h => exact ⟨start D j+i+1,by simp [present,busy]; omega⟩
  | last j i h => exact ⟨start D j+n j,by simp [present,busy]; omega,terminal d bound j⟩
  | root s => exact ⟨early D s,by simp [present,active,trail]; omega⟩
  | step s i _ => exact ⟨early D s+i+1,by simp [present,trail]; omega⟩

theorem occurs (d : 2 ≤ D) (bound : Bounded D n) {l} (ok : Allowed D n l) :
    ∃ t, present D n t l := by
  cases l with
  | base r =>
    cases r with
    | next => exact ⟨_,terminal d bound e⟩
    | prev => exact ⟨_,initial d bound a⟩
    | keep => exact ⟨0,trivial⟩
    | r0 => exact ⟨_,terminal d bound a⟩
    | l0 => exact ⟨_,terminal d bound rev⟩
    | p0 => exact ⟨_,terminal d bound b⟩
    | r1 => exact ⟨_,terminal d bound c⟩
    | l1 => exact ⟨_,initial d bound rev⟩
  | leaf s i => exact ⟨early D s + i,ok,by omega,by omega⟩
  | site j i => exact ⟨start D j + i,ok,by omega,by omega⟩

def StripEdge (D : Int) (H : Profile) (u v : Node) :=
  ∃ n l m, Link D (H n) l m ∧ rename n l = u ∧ rename n m = v

theorem cover_edge (d : 2 ≤ D) (bound : ∀ i, Bounded D (H i)) {u v}
    (h : StripEdge D H u v) : ∃ t : Int × Int,
    bag D H t.1 t.2 u ∧ bag D H t.1 t.2 v := by
  obtain ⟨n,l,m,f,rfl,rfl⟩ := h
  obtain ⟨t,a,b⟩ := covered d (bound n) f
  exact ⟨(n,t),⟨l,rfl,a⟩,⟨m,rfl,b⟩⟩

/-- Finite subgraphs of the strip have pathwidth at most four. Each
label is either a shared centre or a vertex local to a channel. Bind
H i j to the number of internal vertices replacing edge j in block i.
D bounds these counts and the number of vertices on each pendant.
As in the six-slot proof, sample one witnessing time for each vertex
and edge, using the induced total preorder. -/
theorem pathwidth_four {W : Type} [Fintype W] (d : 2 ≤ D) (bound : ∀ i, Bounded D (H i))
    (edge : W → W → Prop) (label : W → Node) (inj : Function.Injective label)
    (vertices : ∀ x, ∃ n l, Allowed D (H n) l ∧ rename n l = label x)
    (edges : ∀ x y, edge x y →
      StripEdge D H (label x) (label y) ∨ StripEdge D H (label y) (label x)) :
    Nonempty (Decomposition edge 4) := by
  classical
  have pair (p : W × W) : ∃ t : Int × Int,
      bag D H t.1 t.2 (label p.1) ∧ (edge p.1 p.2 → bag D H t.1 t.2 (label p.2)) := by
    by_cases h : edge p.1 p.2
    · rcases edges _ _ h with e|e
      · obtain ⟨t,a,b⟩ := cover_edge d bound e
        exact ⟨t,a,fun _ => b⟩
      · obtain ⟨t,a,b⟩ := cover_edge d bound e
        exact ⟨t,b,fun _ => a⟩
    · obtain ⟨n,l,a,b⟩ := vertices p.1
      obtain ⟨t,r⟩ := occurs d (bound n) a
      exact ⟨(n,t),⟨l,b,r⟩,fun e => (h e).elim⟩
  let T (p : W × W) := Classical.choose (pair p)
  have spec (p : W × W) : bag D H (T p).1 (T p).2 (label p.1) ∧
      (edge p.1 p.2 → bag D H (T p).1 (T p).2 (label p.2)) := Classical.choose_spec (pair p)
  refine ⟨⟨W × W,inferInstance,fun a b => before (T a).1 (T a).2 (T b).1 (T b).2,
    ?_,?_,fun a x => bag D H (T a).1 (T a).2 (label x),
    fun x => ⟨(x,x),(spec (x,x)).1⟩,
    fun x y h => ⟨(x,y),(spec (x,y)).1,(spec (x,y)).2 h⟩,
    fun _ _ _ _ ij jk a b => contiguous a b ij jk,?_⟩⟩
  · intro a b; unfold before; omega
  · intro a b c; unfold before; omega
  · intro i
    obtain ⟨f,h⟩ := five_slots d bound (T i).1 (T i).2
    refine ⟨fun x => f ⟨label x.val,x.property⟩,?_⟩
    intro x y he
    exact Subtype.ext (inj (congrArg Subtype.val (h _ _ he)))

end Mobile.SmallWidth
