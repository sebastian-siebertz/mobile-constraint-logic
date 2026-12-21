module
public import Mobile.Contract
public import Mobile.Glue

/-! # General outer-face attachment (§4, Size and embedding)

We use the cut-open boundary-walk description of an outerplane embedding.
Read the outer walks of the components in order, giving each visit its own
corner, and keep a second copy of the starting corner at the end if needed.
Isolated vertices get a single corner. A vertex visited more than once can
be drawn as a small disk before cutting, with noncrossing identification
arcs joining its successive corners inside the disk. Ordinary edges are
drawn between their incident corners. Each weighted edge designates one
boundary step, in either direction, including either visit to a bridge.

The Lean input is this combinatorial description. We do not assume there
is a linear order of the *vertices* with consecutive weighted endpoints.
We draw the graph on the split corners, choose one private path per
original vertex, and contract identification arcs. The result is a
noncrossing order of the actual vertices of the assembled token graph.
-/
@[expose] public section
noncomputable section
namespace Mobile.Board
open Drawing Build Sum
open scoped Classical
variable {W E : Type}

/-- An outer-face certificate. Coordinates may have gaps between components.
The auxiliary graph on corners contains the ordinary arcs and the arcs
identifying repeated visits to a vertex. The latter must connect every
fibre, and may be chosen as a tree. The consecutive weighted steps need
no additional test for crossings. -/
structure CornerTable (G : Board W E) where
  Corner : Type
  owner : Corner → W
  rep : W → Corner
  section_rep : ∀ x, owner (rep x) = x
  arcs : Graph Corner
  connected : ∀ i j, owner i = owner j →
    Route arcs (fun k => owner k = owner i) i j
  ordinary : ∀ {x y}, x ≠ y → G.adj x y →
    ∃ i j, owner i = x ∧ owner j = y ∧ arcs.edge i j
  atEnd : E → Bool → Corner
  ports : ∀ e b, owner (atEnd e b) = G.port e b
  rank : Corner → ℤ
  inj : Function.Injective rank
  nested : ∀ {w x y z}, arcs.edge w x → arcs.edge y z →
    ¬ (rank w < rank y ∧ rank y < rank x ∧ rank x < rank z)

/-- Each named boundary occurrence occupies one gap of the linear order. -/
structure BoundaryWalk (G : Board W E) extends CornerTable G where
  adjacent : ∀ e, rank (atEnd e false)+1 = rank (atEnd e true) ∨
    rank (atEnd e true)+1 = rank (atEnd e false)
  distinct : Function.Injective (fun e => min (rank (atEnd e false)) (rank (atEnd e true)))

namespace BoundaryWalk
variable {G : Board W E} (s : BoundaryWalk G)

def splitBoard : Board s.Corner E where
  adj := s.arcs.edge
  symm := s.arcs.symm
  port := s.atEnd
  cost := G.cost
  positive := G.positive

def spine : s.splitBoard.Spine where
  rank := s.rank
  inj := s.inj
  nested := s.nested
  unit := s.adjacent
  distinct := s.distinct

variable {A P : ℕ}

def project : Node s.splitBoard A P → Node G A P
  | inl (x,i) => inl (s.owner x,i)
  | inr ⟨e,p⟩ => inr ⟨e,p⟩

def choose : Node G A P → Node s.splitBoard A P
  | inl (x,i) => inl (s.rep x,i)
  | inr ⟨e,p⟩ => inr ⟨e,p⟩

theorem section_node (u : Node G A P) : s.project (s.choose u) = u := by
  rcases u with ⟨x,i⟩|⟨e,p⟩ <;> simp only [choose,project,s.section_rep]

variable (hp : 0 < P)

theorem project_embed (e : E) (p : Interlock.V) :
    s.project (embed s.splitBoard A P hp e p) = embed G A P hp e p := by
  unfold embed
  change (s.project (if h : InLock G A e p ∧ Interlock.interior p = 1 then
    inr ⟨e,⟨p,h⟩⟩ else portId s.splitBoard A P hp (s.atEnd e (decide (p = .y)))) = _)
  split
  · rfl
  · simp only [portId,project,s.ports]

theorem along_corners (T : Node s.splitBoard A P → Prop)
    (i j : s.Corner) (same : s.owner i = s.owner j)
    (ok : ∀ k, s.owner k = s.owner i → T (portId s.splitBoard A P hp k)) :
    Route (graph s.splitBoard A P hp) T
      (portId s.splitBoard A P hp i) (portId s.splitBoard A P hp j) := by
  have p := s.connected i j same
  clear same
  induction p with
  | refl => exact .refl
  | @tail x y _ e ih =>
    have ne : x ≠ y := by rintro rfl; exact s.arcs.loopless x e.1
    exact ih.tail ⟨Link.plain x y ne e.1,ok _ e.2.1,ok _ e.2.2⟩

theorem approach {C : Node G A P → Prop} (i : s.Corner)
    (ok : C (portId G A P hp (s.owner i))) :
    Route (graph s.splitBoard A P hp) (fun u => C (s.project u))
      (s.choose (portId G A P hp (s.owner i))) (portId s.splitBoard A P hp i) := by
  apply s.along_corners hp _ (s.rep (s.owner i)) i (s.section_rep _)
  intro k eq
  change C (portId G A P hp (s.owner k))
  rwa [eq,s.section_rep]

theorem approach_lock {C : Node G A P → Prop} {e : E} {p : Interlock.V}
    (ok : C (embed G A P hp e p)) :
    Route (graph s.splitBoard A P hp) (fun u => C (s.project u))
      (s.choose (embed G A P hp e p)) (embed s.splitBoard A P hp e p) := by
  rw [← s.project_embed hp] at ok ⊢
  unfold embed
  split
  · exact .refl
  · rename_i h
    rw [embed,dite_eq_right h] at ok
    exact s.approach hp _ ok

theorem lift_edge {u v : Node G A P} (edge : (graph G A P hp).edge u v) :
    Route (graph s.splitBoard A P hp) (fun w => s.project w = u ∨ s.project w = v)
      (s.choose u) (s.choose v) := by
  cases edge with
  | path w i j step =>
    exact .single ⟨Link.path (s.rep w) i j step,.inl (s.section_node _),.inr (s.section_node _)⟩
  | plain w z n a =>
    obtain ⟨i,j,rfl,rfl,ij⟩ := s.ordinary n a
    have ne : i ≠ j := fun eq => n (congrArg s.owner eq)
    let C (u : Node G A P) :=
      u = portId G A P hp (s.owner i) ∨ u = portId G A P hp (s.owner j)
    have l := s.approach hp (C := C) i (.inl rfl)
    have r := s.approach hp (C := C) j (.inr rfl)
    exact (l.tail ⟨Link.plain i j ne ij,.inl rfl,.inr rfl⟩).trans (reverse r)
  | lock e p q ip iq ad n =>
    let C (u : Node G A P) := u = embed G A P hp e p ∨ u = embed G A P hp e q
    have l := s.approach_lock hp (C := C) (e := e) (p := p) (.inl rfl)
    have r := s.approach_lock hp (C := C) (e := e) (p := q) (.inr rfl)
    have ne : embed s.splitBoard A P hp e p ≠ embed s.splitBoard A P hp e q := by
      intro eq
      apply n
      rw [← s.project_embed hp,← s.project_embed hp,eq]
    exact (l.tail ⟨Link.lock e p q ip iq ad ne,.inl (s.project_embed hp _ _),
      .inr (s.project_embed hp _ _)⟩).trans (reverse r)

/-- Outerplanarity preservation for arbitrary weighted boundary steps,
including bridges, cycles and shared weighted endpoints. -/
def drawing (A : ℕ) {P : ℕ} (hp : 0 < P) : Drawing (graph G A P hp).edge :=
  (Build.drawing s.spine A hp).contract s.project s.choose s.section_node (s.lift_edge hp)

end BoundaryWalk

/-- A cyclic version of the same certificate. A weighted step, in the
specified direction, may now wrap from the last position to the first. -/
structure BoundaryCycle (G : Board W E) extends CornerTable G where
  first : Corner
  last : ℤ
  bounds : ∀ i, rank first ≤ rank i ∧ rank i ≤ last
  dir : E → Bool
  next : ∀ e, rank (atEnd e (dir e))+1 = rank (atEnd e (!dir e)) ∨
    rank (atEnd e (dir e)) = last ∧ atEnd e (!dir e) = first
  distinct : Function.Injective (fun e => rank (atEnd e (dir e)))

namespace BoundaryCycle
variable {G : Board W E} (s : BoundaryCycle G)

/-- The extra corner is a second visit to the first one. -/
def original : Option s.Corner → s.Corner
  | none => s.first
  | some i => i

def position : Option s.Corner → ℤ
  | none => s.last + 1
  | some i => s.rank i

def cutArcs : Graph (Option s.Corner) where
  edge
    | some i, some j => s.arcs.edge i j
    | none, some j => j = s.first
    | some i, none => i = s.first
    | none, none => False
  symm := by
    rintro (_|i) (_|j) e
    · contradiction
    · exact e
    · exact e
    · exact s.arcs.symm e
  loopless := by
    rintro (_|i)
    · exact id
    · exact s.arcs.loopless i

theorem position_inj : Function.Injective s.position := by
  rintro (_|i) (_|j) h
  · rfl
  · have := s.bounds j; simp only [position] at h; omega
  · have := s.bounds i; simp only [position] at h; omega
  · exact congrArg some (s.inj h)

theorem cut_nested {w x y z} (e : s.cutArcs.edge w x) (f : s.cutArcs.edge y z) :
    ¬ (s.position w < s.position y ∧ s.position y < s.position x ∧
       s.position x < s.position z) := by
  have up (k : Option s.Corner) : s.position k ≤ s.last + 1 := by
    cases k with
    | none => exact le_rfl
    | some i => have := s.bounds i; simp only [position]; omega
  have l := up y
  have r := up z
  cases w with
  | none => exact fun alt => not_lt_of_ge l alt.1
  | some i =>
    have := s.bounds i
    cases x with
    | none => exact fun alt => not_lt_of_ge r alt.2.2
    | some j =>
      cases y with
      | none => exact fun alt => not_lt_of_ge r (lt_trans alt.2.1 alt.2.2)
      | some k =>
        cases z with
        | none =>
          change k = s.first at f
          subst k; simp only [position]; omega
        | some m => exact s.nested (w := i) (x := j) (y := k) (z := m) e f

theorem cut_reach (i j : Option s.Corner) (same : s.owner (s.original i) = s.owner (s.original j)) :
    Route s.cutArcs (fun k => s.owner (s.original k) = s.owner (s.original i)) i j := by
  have reach (x y : s.Corner) (eq : s.owner x = s.owner y) :
      Route s.cutArcs (fun k => s.owner (s.original k) = s.owner x) (some x) (some y) := by
    have r := s.connected x y eq
    clear eq
    induction r with
    | refl => exact .refl
    | @tail a b _ e ih => exact ih.tail ⟨e.1,e.2.1,e.2.2⟩
  rcases i with _|i <;> rcases j with _|j
  · exact .refl
  · exact Relation.ReflTransGen.head (b := some s.first) ⟨rfl,rfl,rfl⟩ (reach s.first j same)
  · exact (reach i s.first same).tail ⟨rfl,same.symm,same.symm⟩
  · exact reach i j same

def cutEnd (e : E) (b : Bool) : Option s.Corner :=
  if b = s.dir e then some (s.atEnd e b)
  else if s.rank (s.atEnd e (s.dir e)) = s.last then none else some (s.atEnd e b)

theorem cut_ports (e : E) (b : Bool) :
    s.owner (s.original (s.cutEnd e b)) = G.port e b := by
  have high := (s.bounds (s.atEnd e (!s.dir e))).2
  unfold cutEnd
  split
  · exact s.ports e b
  next h =>
    split
    next bound =>
      have eq : b = !s.dir e := by cases b <;> cases a : s.dir e <;> simp_all
      rw [eq,← s.ports,(s.next e).resolve_left (by omega) |>.2]
      rfl
    · exact s.ports e b

theorem cut_step (e : E) :
    s.position (s.cutEnd e (s.dir e)) = s.rank (s.atEnd e (s.dir e)) ∧
    s.position (s.cutEnd e (!s.dir e)) = s.rank (s.atEnd e (s.dir e)) + 1 := by
  have ne : (!s.dir e) ≠ s.dir e := by cases s.dir e <;> decide
  simp only [cutEnd,ne,ite_true,ite_false]
  split
  next h => simp [position,h]
  next h => exact ⟨rfl,(s.next e).resolve_right (fun k => h k.1) |>.symm⟩

def cut : BoundaryWalk G where
  Corner := Option s.Corner
  owner i := s.owner (s.original i)
  rep x := some (s.rep x)
  section_rep := s.section_rep
  arcs := s.cutArcs
  connected := s.cut_reach
  ordinary := by
    intro x y n a
    obtain ⟨i,j,p,q,h⟩ := s.ordinary n a
    exact ⟨some i,some j,p,q,h⟩
  atEnd := s.cutEnd
  ports := s.cut_ports
  rank := s.position
  inj := s.position_inj
  nested := s.cut_nested
  adjacent := by
    intro e
    have := s.cut_step e
    cases t : s.dir e <;> simp only [t,Bool.not_false,Bool.not_true] at this <;> omega
  distinct := by
    have low (e : E) :
        min (s.position (s.cutEnd e false)) (s.position (s.cutEnd e true)) =
        s.rank (s.atEnd e (s.dir e)) := by
      have := s.cut_step e
      cases t : s.dir e <;> simp only [t,Bool.not_false,Bool.not_true] at this <;> omega
    intro e f eq
    exact s.distinct ((low e).symm.trans (eq.trans (low f)))

def drawing (A : ℕ) {P : ℕ} (hp : 0 < P) : Drawing (graph G A P hp).edge :=
  s.cut.drawing A hp

end BoundaryCycle
end Mobile.Board
