module
public import Mobile.Encoding
public import Mobile.Assembly

/-! # Composition of the reachability arguments

This module factors the reduction through the correspondence on individual
steps. Compile, BoardCoordinates and Routines supply the implementations.
Main proves the concrete reachability equivalence and geometry bounds.
-/
@[expose] public section
namespace Mobile
variable {V E U : Type}

/-- Correspondence on individual steps, restricted to related states.
The relation may exclude ill-formed configurations on either side. -/
structure Coordinates (S : Zigzag.Scan) (G : Board V E) where
  matchesState : Zigzag.State → State V E → Prop
  forward : ∀ {p s q}, matchesState p s → Zigzag.Neighbor S p q →
    ∃ t, G.Step s t ∧ matchesState q t
  backward : ∀ {p s t}, matchesState p s → G.Step s t →
    ∃ q, Zigzag.Neighbor S p q ∧ matchesState q t

/-- At prescribed endpoints the full physical configuration, including
the budget, and its coordinate description determine each other. -/
def Coordinates.Exact {S G} (B : Coordinates S G) (p : Zigzag.State) (s : State V E) :=
  B.matchesState p s ∧ (∀ t, B.matchesState p t → t = s) ∧
  (∀ q, B.matchesState q s → q = p)

theorem Coordinates.walk_iff {S} {G : Board V E} (B : Coordinates S G)
    {p q s t} (start : B.matchesState p s) (finish : B.Exact q t) :
    Zigzag.Walk (Zigzag.Arc S) p q ↔ G.Walk s t := by
  constructor
  · intro w
    have lift {z} (r : Zigzag.Walk (Zigzag.Arc S) p z) :
        ∃ y, G.Walk s y ∧ B.matchesState z y := by
      induction r with
      | refl => exact ⟨s,.refl,start⟩
      | next _ step ih =>
        obtain ⟨y,path,h⟩ := ih
        obtain ⟨k,a,b⟩ := B.forward h step
        exact ⟨k,path.tail a,b⟩
    obtain ⟨y,r,h⟩ := lift w
    exact finish.2.1 y h ▸ r
  · intro w
    have lift {z} (r : G.Walk s z) :
        ∃ y, Zigzag.Walk (Zigzag.Arc S) p y ∧ B.matchesState y z := by
      induction r with
      | refl => exact ⟨p,.refl,start⟩
      | tail _ step ih =>
        obtain ⟨y,path,h⟩ := ih
        obtain ⟨k,a,b⟩ := B.backward h step
        exact ⟨k,.next path a,b⟩
    obtain ⟨y,r,h⟩ := lift w
    exact finish.2.2 y h ▸ r

theorem word_iff_slides [Fintype V] [Fintype E] [Fintype U]
    {H : Words.Digraph} [DecidableRel H] {q n : Nat} {P : Score.Program}
    {G : Board V E} {T : Graph U} {A C : Nat}
    (D : Encoding H q n P) (B : Coordinates P.scan G)
    (F : G.Assembly T A) (R : F.Routines C)
    (hq : 0 < q) (large : C < A)
    (u v : Words.Word) (hu : Words.Valid q H none u) (hv : Words.Valid q H none v)
    (lu : u.length = n) (lv : v.length = n)
    (s t : State V E) (hs : G.Admissible C s) (ht : G.Admissible C t)
    (start : B.matchesState (D.start u) s) (finish : B.Exact (D.start v) t) :
    Relation.ReflTransGen (Words.Change q H) u v ↔ T.Reach (R.encode s) (R.encode t) :=
  (D.word_iff_zigzag hq u v hu hv lu lv).trans
    ((B.walk_iff start finish).trans (F.simulation R large hs ht))

end Mobile
