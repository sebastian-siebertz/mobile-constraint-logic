module
public import Mobile.Interlock

@[expose] public section
/-! # Six tracks for the path decomposition (§4.7)

Use an infinite strip of binary channels. Deleting vertices gives finite
strips, shorter banks and forced channels. Each channel has a local integer
clock, and consecutive clocks are concatenated lexicographically.
The colors below are bag slots, so they may change at a channel boundary.
-/
namespace Mobile.Width
open Interlock Interlock.V Interlock.Bank

/-- D bounds the length of every bank and the number of non-port sites of
each private path. Local interlock time runs from -D through 2D+5. -/
def internal (D : Int) : V → Prop
  | site _ i => (i : Int) < D
  | h | u | v => True
  | _ => False

def live (D t : Int) : V → Prop
  | x => -D ≤ t ∧ t ≤ 2*D+5
  | y => D+3 ≤ t ∧ t ≤ 2*D+5
  | h => 0 ≤ t ∧ t ≤ D+2
  | v => D+1 ≤ t ∧ t ≤ D+2
  | u => D+2 ≤ t ∧ t ≤ D+4
  | site X i => -(i:Int)-1 ≤ t ∧ t ≤ -(i:Int)
  | site B i => D-i ≤ t ∧ t ≤ D+1-i
  | site Y i => D+4+i ≤ t ∧ t ≤ D+5+i
  | outside _ => False

def slot : V → Nat
  | x | outside _ => 0
  | y | h => 1
  | v => 2
  | u => 3
  | site X i | site Y i => 2 + i%2
  | site B i => 3 - i%2

variable {D t : Int} {p q : V}

theorem lock_slots (d : 8 ≤ D) (a : internal D p) (b : internal D q)
    (l : live D t p) (r : live D t q) (e : slot p = slot q) : p = q := by
  cases p <;> try (rename_i k _; cases k)
  all_goals cases q <;> try (rename_i k _; cases k)
  all_goals simp [internal,live,slot] at * <;> omega

theorem lock_bounds (d : 8 ≤ D) (a : internal D p) (l : live D t p) :
    -D ≤ t ∧ t ≤ 2*D+5 ∧ 1 ≤ slot p ∧ slot p ≤ 3 ∧ (slot p = 1 → t ≤ D+2) := by
  cases p <;> try (rename_i k _; cases k)
  all_goals simp [internal,live,slot] at * <;> omega

def first (D : Int) : V → Int
  | x => -D
  | y => D+3
  | h => 0
  | v => D+1
  | u => D+2
  | site X i => -(i:Int)-1
  | site B i => D-i
  | site Y i => D+4+i
  | outside _ => 0

def valid (D : Int) (p : V) := internal D p ∨ p = x ∨ p = y

theorem lock_vertex (d : 8 ≤ D) (a : valid D p) : live D (first D p) p := by
  cases p <;> try (rename_i k _; cases k)
  all_goals simp [valid,internal,live,first] at * <;> omega

theorem lock_edge (d : 8 ≤ D) (a : valid D p) (b : valid D q) (e : Edge p q) :
    ∃ t, live D t p ∧ live D t q := by
  refine ⟨max (first D p) (first D q),?_⟩
  cases e with
  | line k i => cases k <;> simp [valid,internal,live,first] at * <;> omega
  | fan k i _ => cases k <;> simp [valid,internal,live,first,ctrl] at * <;> omega
  | _ => simp [valid,internal,live,first] at * <;> omega

inductive R | prev | keep | next | r0 | l0 | p0 | r1 | l1
inductive J | a | b | c | rev | e
inductive K | center | right0 | left0 | write | right1 | left1
open R J K

def role : K → R
  | center => keep
  | right0 => r0
  | left0 => l0
  | write => p0
  | right1 => r1
  | left1 => l1

def fromR : J → R | a => prev | b => r0 | c => p0 | rev => l1 | e => l0
def toR : J → R | a => r0 | b => p0 | c => r1 | rev => l0 | e => next

def active (D t : Int) : R → Prop
  | prev => t ≤ 5*D
  | keep => True
  | next => 43*D+3 ≤ t
  | r0 => 3*D+3 ≤ t ∧ t ≤ 15*D
  | l0 => 6*D ≤ t ∧ t ≤ 45*D
  | p0 => 13*D+3 ≤ t ∧ t ≤ 28*D
  | r1 => 23*D+3 ≤ t ∧ t ≤ 28*D
  | l1 => 28*D ≤ t ∧ t ≤ 33*D+5

def color : R → Nat
  | prev | l1 => 0
  | keep => 1
  | next => 2
  | r0 | r1 => 3
  | p0 => 4
  | l0 => 5

def clock (D t : Int) : J → Int
  | a => t-2*D
  | b => t-12*D
  | c => t-22*D
  | rev => t-31*D
  | e => t-42*D

def tick (D s : Int) : J → Int
  | a => s+2*D
  | b => s+12*D
  | c => s+22*D
  | rev => s+31*D
  | e => s+42*D

def start (D : Int) : K → Int
  | center => -2*D
  | right0 => 6*D
  | left0 => 8*D
  | write => 25*D+1
  | right1 => 26*D+2
  | left1 => 28*D+1

def paint (j : J) (s : Nat) :=
  if s = 1 then (match j with | rev => 2 | _ => color (toR j)) else
  match j with
  | a => s+2
  | b | c => 2*(s-2)
  | rev | e => s+1

def stripe (k : K) (i : Nat) :=
  match k with
  | center | left1 => 3+i%2
  | right0 | left0 => 4*(i%2)
  | write | right1 => 2*(i%2)

def busy (D t : Int) (j : J) (s : Nat) :=
  -D ≤ clock D t j ∧ clock D t j ≤ 2*D+5 ∧
  1 ≤ s ∧ s ≤ 3 ∧ (s = 1 → clock D t j ≤ D+2)

def trail (D t : Int) (k : K) (i : Nat) :=
  (i:Int) < D ∧ start D k + i ≤ t ∧ t ≤ start D k + i + 1

inductive Local
  | base (r : R)
  | lock (j : J) (p : V)
  | leaf (k : K) (i : Nat)
open Local

def present (D t : Int) : Local → Prop
  | base r => active D t r
  | lock j p => internal D p ∧ live D (clock D t j) p
  | leaf k i => trail D t k i

def track : Local → Nat
  | base r => color r
  | lock j p => paint j (slot p)
  | leaf k i => stripe k i

variable {j j' : J} {k k' : K} {s s' i i' : Nat} {r : R}

set_option maxHeartbeats 1500000 in
theorem different₁ (d : 8 ≤ D) (h : active D t r) (m : busy D t j s) :
    color r ≠ paint j s := by
  cases r <;> cases j <;> simp [active,color,paint,busy,clock,toR] at * <;> (try split) <;> omega

set_option maxHeartbeats 1500000 in
theorem different₂ (d : 8 ≤ D) (h : active D t r) (m : trail D t k i) :
    color r ≠ stripe k i := by
  cases r <;> cases k <;> simp [active,color,stripe,trail,start] at * <;> omega

set_option maxHeartbeats 1500000 in
theorem different₃ (d : 8 ≤ D) (h : busy D t j s) (m : trail D t k i) : False := by
  cases j <;> cases k <;> simp [busy,clock,trail,start] at * <;> omega

set_option maxHeartbeats 1500000 in
theorem unique_job (d : 8 ≤ D) (h : busy D t j s) (m : busy D t j' s') :
    j = j' := by
  cases j <;> cases j' <;> simp [busy,clock] at * <;> omega

theorem unique_color (h : busy D t j s) (m : busy D t j s') (e : paint j s = paint j s') :
    s = s' := by
  unfold busy at h m
  have f : s = 1 ∨ s = 2 ∨ s = 3 := by omega
  have g : s' = 1 ∨ s' = 2 ∨ s' = 3 := by omega
  rcases f with rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl <;> cases j <;>
    simp [paint,color,toR] at *

theorem busy_of (d : 8 ≤ D) (h : internal D p ∧ live D (clock D t j) p) :
    busy D t j (slot p) := lock_bounds d h.1 h.2

set_option maxHeartbeats 2500000 in
theorem slots (d : 8 ≤ D) {l m} (a : present D t l) (b : present D t m)
    (e : track l = track m) : l = m := by
  cases l <;> cases m <;> simp only [present,track] at *
  case base.base r r' =>
    cases r <;> cases r' <;> simp [active,color] at * <;> omega
  case base.lock => exact (different₁ d a (busy_of d b) e).elim
  case lock.base => exact (different₁ d b (busy_of d a) e.symm).elim
  case base.leaf => exact (different₂ d a b e).elim
  case leaf.base => exact (different₂ d b a e.symm).elim
  case leaf.lock => exact (different₃ d (busy_of d b) a).elim
  case lock.leaf => exact (different₃ d (busy_of d a) b).elim
  case lock.lock =>
    have u := unique_job d (busy_of d a) (busy_of d b)
    cases u
    rw [lock_slots d a.1 b.1 a.2 b.2 (unique_color (busy_of d a) (busy_of d b) e)]
  case leaf.leaf k i k' i' =>
    cases k <;> cases k' <;> simp [stripe,trail,start] at * <;> omega

inductive Node
  | T (i : Int)
  | own (i : Int) (l : Local)
open Node

def rename (i : Int) : Local → Node
  | base prev => T i
  | base keep => T (i+1)
  | base next => T (i+2)
  | l => own i l

def bag (D i t : Int) (z : Node) :=
  ∃ l, rename i l = z ∧ present D t l

theorem limit (d : 8 ≤ D) {l} (a : present D t l) : track l < 6 := by
  cases l with
  | base r => cases r <;> decide
  | lock j p =>
    have h := busy_of d a
    change paint j (slot p) < 6
    cases j <;> simp [busy,paint,color,toR] at * <;> (try split) <;> omega
  | leaf k i => cases k <;> simp [track,stripe] <;> omega

/-- At every time each vertex in the bag can be assigned a distinct slot
in Fin 6, including during private path sweeps. -/
theorem six_slots (d : 8 ≤ D) (n t : Int) :
    ∃ f : {z // bag D n t z} → Fin 6, ∀ x y, f x = f y → x = y := by
  let L (x : {z // bag D n t z}) := Classical.choose x.property
  have H (x : {z // bag D n t z}) : rename n (L x) = x.val ∧ present D t (L x) :=
    Classical.choose_spec x.property
  refine ⟨fun x => ⟨track (L x),limit d (H x).2⟩,?_⟩
  intro x y he
  have e := slots d (H x).2 (H y).2 (congrArg Fin.val he)
  exact Subtype.ext ((H x).1.symm.trans ((congrArg (rename n) e).trans (H y).1))

def before (i s j t : Int) := i < j ∨ i = j ∧ s ≤ t

theorem center_bag {i z : Int} : bag D i t (T z) ↔
    (z = i ∧ t ≤ 5*D) ∨ z = i+1 ∨ (z = i+2 ∧ 43*D+3 ≤ t) := by
  constructor
  · rintro ⟨l,h,a⟩
    cases l with
    | base r => cases r <;> simp [rename,present,active] at * <;> omega
    | _ => simp [rename] at h
  · rintro (⟨rfl,h⟩|rfl|⟨rfl,h⟩)
    · exact ⟨base prev,rfl,h⟩
    · exact ⟨base keep,rfl,trivial⟩
    · exact ⟨base next,rfl,h⟩

theorem own_bag {i z : Int} {l} : bag D i t (own z l) ↔
    i = z ∧ rename i l = own i l ∧ present D t l := by
  constructor
  · rintro ⟨m,h,a⟩
    cases m with
    | base r => cases r <;> simp [rename] at h <;> obtain ⟨rfl,rfl⟩ := h <;> exact ⟨rfl,rfl,a⟩
    | _ => simp [rename] at h; obtain ⟨rfl,rfl⟩ := h; exact ⟨rfl,rfl,a⟩
  · rintro ⟨rfl,h,a⟩
    exact ⟨l,h,a⟩

theorem contiguous {a b c i j k : Int} {n : Node}
    (l : bag D i a n) (r : bag D k c n) (ab : before i a j b) (bc : before j b k c) :
    bag D j b n := by
  unfold before at *
  cases n with
  | T z => simp only [center_bag] at *; omega
  | own z m =>
    rw [own_bag] at l r ⊢
    have eq : j = i := by omega
    subst j
    refine ⟨l.1,l.2.1,?_⟩
    have h := l.2.2
    have g := r.2.2
    have : a ≤ b ∧ b ≤ c := by omega
    cases m with
    | base w => cases w <;> simp [present,active] at * <;> omega
    | leaf => simp [present,trail] at *; omega
    | lock w f =>
      refine ⟨h.1,?_⟩
      have m := h.2
      have n := g.2
      have mid : (clock D a w ≤ clock D b w ∧ clock D b w ≤ clock D c w) ∨
          (clock D c w ≤ clock D b w ∧ clock D b w ≤ clock D a w) := by
        cases w <;> simp [clock] <;> omega
      cases f <;> try (rename_i bank _; cases bank)
      all_goals simp [live] at m n ⊢ <;> omega

def attach (j : J) : V → Local
  | x => base (fromR j)
  | y => base (toR j)
  | w => lock j w

theorem extend (d : 8 ≤ D) (a : valid D p) (h : live D t p) (j : J) :
    present D (tick D t j) (attach j p) := by
  have eq : clock D (tick D t j) j = t := by cases j <;> simp [clock,tick] <;> omega
  cases p with
  | x | y => cases j <;> simp [present,attach,active,tick,fromR,toR,live] at * <;> omega
  | _ => simp [attach,present,eq,valid] at *; exact ⟨a,h⟩

inductive Link (D : Int) : Local → Local → Prop
  | zig : Link D (base prev) (base keep)
  | match0 : Link D (base r0) (base l0)
  | match1 : Link D (base r1) (base l1)
  | write0 : Link D (base p0) (base l0)
  | write1 : Link D (base p0) (base l1)
  | weighted (j : J) (p q : V) : valid D p → valid D q → Edge p q →
      Link D (attach j p) (attach j q)
  | root (k : K) : Link D (base (role k)) (leaf k 0)
  | step (k : K) (i : Nat) : (i:Int)+1 < D → Link D (leaf k i) (leaf k (i+1))

theorem covered (d : 8 ≤ D) {l m} (edge : Link D l m) (n : Int) :
    ∃ t, bag D n t (rename n l) ∧ bag D n t (rename n m) := by
  suffices ∃ t, present D t l ∧ present D t m by
    obtain ⟨t,a,b⟩ := this
    exact ⟨t,⟨l,rfl,a⟩,m,rfl,b⟩
  cases edge with
  | zig => exact ⟨0,by simp [present,active]; omega⟩
  | match0 => exact ⟨6*D,by simp [present,active]; omega⟩
  | match1 | write0 | write1 => exact ⟨28*D,by simp [present,active]; omega⟩
  | weighted j p q a b h =>
    obtain ⟨t,l,r⟩ := lock_edge d a b h
    exact ⟨tick D t j,extend d a l j, extend d b r j⟩
  | root k => exact ⟨start D k,by cases k <;> simp [role,present,active,trail,start] <;> omega⟩
  | step k i _ => exact ⟨start D k+i+1, by simp [present,trail]; omega⟩

end Mobile.Width
