module
public import Mobile.Simulation
public import Mobile.Interlock

/-! # From local three-bank views to the simulation hypotheses

Port false is x and port true is y. Project every slide to each incident
interlock, including moves that merely touch a port. Stability, blocking,
availability and capacity follow from the three-bank proofs.
-/
@[expose] public section
namespace Mobile.Board
open Sum Interlock
variable {W E U : Type} [Fintype U]
variable (G : Board W E) (H : Graph U) (A : ℕ)

def side (b : Bool) : Interlock.V := if b then .y else .x

def amount (e : E) (s : Placement) :=
  load (A + G.cost e false) (A + G.cost e true) s

structure Assembly extends Accounting H W E where
  portId : W → U
  loc : E → U → Interlock.V
  localState : H.Placement → E → Placement
  portLoc : ∀ e b, loc e (portId (G.port e b)) = side b
  identify : ∀ e i b, loc e i = side b → i = portId (G.port e b)
  portBin : ∀ w, bin (portId w) = inl w
  portEdges : ∀ i j x y, H.edge i j → bin i = inl x → bin j = inl y → x ≠ y →
    i = portId x ∧ j = portId y ∧
      (G.adj x y ∨ ∃ e b, G.port e b = x ∧ G.port e (!b) = y)
  invariant : ∀ P Q, ok P → H.Move P Q → ok Q
  project : ∀ P Q i j, ok P → H.Along P Q i j → ∀ e,
    Interlock.Slide (A + G.cost e false) (A + G.cost e true)
      (localState P e) (localState Q e) (loc e i) (loc e j)
  loadEq : ∀ P, ok P → ∀ e, G.amount A e (localState P e) +
    ((view P).free (inr e) : Int) = (A : Int) + G.peak e
  headEq : ∀ P, ok P → ∀ e, head (A + G.cost e false) (A + G.cost e true)
      (localState P e) = side ((view P).h e)

namespace Assembly
variable {G H A} (D : G.Assembly H A)
variable {P Q : H.Placement} {i j : U} {e : E}

def Good (P : H.Placement) := D.ok P ∧ G.Bound (D.view P)

theorem positive (a : D.ok P) :
    ¬ G.OpenAt A (D.view P) e ↔ 0 < G.amount A e (D.localState P e) := by
  have := D.loadEq P a e
  unfold OpenAt; omega

theorem stable (a : D.ok P) (m : H.Along P Q i j)
    (u : ¬ G.OpenAt A (D.view P) e) (v : ¬ G.OpenAt A (D.view Q) e) :
    (D.view P).h e = (D.view Q).h e := by
  have b := D.invariant P Q a ⟨i,j,m⟩
  have he := Interlock.fixedHead (D.project P Q i j a m e)
    ((D.positive a).mp u) ((D.positive b).mp v)
  rw [D.headEq P a, D.headEq Q b] at he
  cases h : (D.view P).h e <;> cases k : (D.view Q).h e <;> simp [h,k,side] at *

theorem available {w} (a : D.ok P) (m : H.Along P Q i j)
    (c : G.Closed A (D.view P)) (touched : i = D.portId w ∨ j = D.portId w) :
    G.Available (D.view P).h w := by
  intro f b bport
  by_contra diff
  have M := D.project P Q i j a m f
  have h := blockedOpposite M.src ((D.positive a).mp (c f))
  rw [D.headEq P a] at h
  have op : opposite (side ((D.view P).h f)) = side b := by
    cases b <;> cases he : (D.view P).h f <;> simp [side,opposite,he] at *
  rw [op,← D.portLoc, bport] at h
  rcases touched with rfl|rfl
  · have := h.empty M.src
    have := M.from_occ
    omega
  · exact h.noInput M

theorem loss (a : D.ok P) (m : H.Along P Q i j)
    (u : ¬ G.OpenAt A (D.view P) e)
    (more : (D.view P).free (inr e) < (D.view Q).free (inr e)) :
    j = D.portId (G.port e ((D.view P).h e)) ∧ G.gap (D.view P).h e ≤ (D.view P).free (inr e) := by
  have b := D.invariant P Q a ⟨i,j,m⟩
  have := D.loadEq P a e
  have := D.loadEq Q b e
  have le : G.amount A e (D.localState Q e) < G.amount A e (D.localState P e) := by omega
  obtain ⟨out,cap⟩ := output (D.project P Q i j a m e) ((D.positive a).mp u) le
  rw [D.headEq P a] at out
  rw [out] at cap
  have ca : capacity (A + G.cost e false) (A + G.cost e true) (side ((D.view P).h e)) =
      (A : Int) + G.cost e ((D.view P).h e) := by
    cases (D.view P).h e <;> simp [capacity,side]
  rw [ca] at cap
  change G.amount A e (D.localState P e) ≤ _ at cap
  have := G.gap_add (D.view P).h e
  exact ⟨D.identify e j _ out, by omega⟩

theorem preserves (a : D.Good P) (m : H.Move P Q) : D.Good Q := by
  have b := D.invariant P Q a.1 m
  obtain ⟨i,j,m⟩ := m
  refine ⟨b,fun f => ?_⟩
  have eq := G.gap_add (D.view Q).h f
  by_cases v : G.OpenAt A (D.view Q) f
  · unfold OpenAt at v; omega
  by_cases inc : (D.view Q).free (inr f) < (D.view P).free (inr f)
  · exact (D.loss b ⟨H.symm m.1,fun u => (m.2 u).symm⟩ v inc).2
  have u : ¬ G.OpenAt A (D.view P) f := by unfold OpenAt at *; omega
  have h := D.stable a.1 m u v
  have bd := a.2 f
  unfold gap at bd ⊢
  rw [h] at bd
  omega

theorem gate (a : D.ok P) (m : H.Move P Q) (c : G.Closed A (D.view P))
    (v : G.OpenAt A (D.view Q) e) :
    G.Available (D.view P).h (G.port e ((D.view P).h e)) := by
  obtain ⟨i,j,m⟩ := m
  have u := c e
  have more : (D.view P).free (inr e) < (D.view Q).free (inr e) := by
    unfold OpenAt at *; omega
  exact D.available a m c (.inr (D.loss a m u more).1)

theorem owner_eq (a : D.ok P) (m : H.Along P Q i j)
    (c : G.Closed A (D.view P)) (h : D.bin i = inr e) (ne : D.bin i ≠ D.bin j) :
    G.owner (D.view P).h (D.bin i) = G.owner (D.view P).h (D.bin j) := by
  have b := D.invariant P Q a ⟨i,j,m⟩
  have z := D.toAccounting.transfer a b m (inr e)
  rw [h] at ne
  simp [h,ne] at z
  have out := (D.loss a m (c e) (by omega)).1
  rw [h,out,D.portBin]
  rfl

theorem locality (a : D.ok P) (m : H.Along P Q i j)
    (c : G.Closed A (D.view P)) (c' : G.Closed A (D.view Q)) :
    G.owner (D.view P).h (D.bin i) = G.owner (D.view P).h (D.bin j) ∨
    G.Ordinary (D.view P).h (G.owner (D.view P).h (D.bin i)) (G.owner (D.view P).h (D.bin j)) := by
  by_cases ne : D.bin i = D.bin j
  · exact .inl (congrArg _ ne)
  rcases h : D.bin i with x|f
  · rcases k : D.bin j with y|g
    · have diff : x ≠ y := by intro eq; apply ne; rw [h,k,eq]
      obtain ⟨hx,hy,adj⟩ := D.portEdges i j x y m.1 h k diff
      have vx := D.available a m c (.inl hx)
      have vy := D.available a m c (.inr hy)
      refine .inr ⟨vx,vy,?_⟩
      rcases adj with adj|⟨g,b,r,s⟩
      · exact adj
      · have absurd := (vx g b r).symm.trans (vy g (!b) s)
        cases b <;> contradiction
    · have b := D.invariant P Q a ⟨i,j,m⟩
      have eq := D.owner_eq b ⟨H.symm m.1,fun u => (m.2 u).symm⟩ c' k (Ne.symm ne)
      have stable : (D.view Q).h = (D.view P).h :=
        funext fun l => (D.stable a m (c l) (c' l)).symm
      rw [stable,h,k] at eq
      exact .inl eq.symm
  · have eq := D.owner_eq a m c h ne
    rw [h] at eq
    exact .inl eq

variable [Fintype W] [Fintype E] {C : ℕ}

/-- Only the intended encoding and the loading and path routines are
requested here. Soundness for unintended slides is derived separately. -/
structure Routines (D : G.Assembly H A) (C : ℕ) where
  encode : State W E → H.Placement
  neutral : (E → Bool) → E → W → ℕ → H.Placement
  standard : ∀ s, G.Admissible C s → D.ok (encode s) ∧ G.Encodes A s (D.view (encode s))
  paths : ∀ h x y q, G.total ⟨h,x,q⟩ = C → G.Ordinary h x y → A + q ≤ A + C →
    H.Reach (encode ⟨h,x,q⟩) (encode ⟨h,y,q⟩)
  unload : ∀ (h : E → Bool) e q, let x := G.port e (h e)
    G.Admissible C ⟨h,x,q⟩ → A + G.cost e (h e) ≤ A + q →
      H.Reach (encode ⟨h,x,q⟩) (neutral h e x (q - G.cost e (h e)))
  across : ∀ h k e d, AgreesOff e h k → h e ≠ k e →
    G.Available h (G.port e (h e)) → G.Available k (G.port e (k e)) →
    d + (A + G.cost e (k e)) ≤ A + C →
    H.Reach (neutral h e (G.port e (h e)) d) (neutral k e (G.port e (k e)) d)

omit [Fintype W] in
def implement (R : D.Routines C) : G.Implementation H C A where
  toAccounting := { D.toAccounting with ok := D.Good, balance := fun P a => D.balance P a.1 }
  encode := R.encode
  neutral := R.neutral
  standard := by
    intro s h
    obtain ⟨a,b⟩ := R.standard s h
    refine ⟨⟨a,fun e => ?_⟩,b⟩
    rw [b.full,b.heads]
  invariant := fun _ _ => D.preserves
  capacity := fun _ h => h.2
  fixedHead := by
    rintro P Q a ⟨i,j,m⟩ e
    exact D.stable a.1 m
  gate := fun _ _ a m _ => D.gate a.1 m
  localEdge := fun _ _ _ _ a => D.locality a.1
  paths := R.paths
  unload := R.unload
  across := R.across

theorem simulation (R : D.Routines C) {s z} (scale : C < A)
    (hs : G.Admissible C s) (hz : G.Admissible C z) :
    G.Walk s z ↔ H.Reach (R.encode s) (R.encode z) :=
  (D.implement R).equivalence scale hs hz

end Assembly
end Mobile.Board
