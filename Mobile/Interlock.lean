module
public import Std

@[expose] public section
/-!
# Three-bank interlock

Zero-based indexing for the banks. `outside i` enumerates arbitrary exterior vertices.
A projected slide is also allowed between a port and the exterior, or within the exterior.
All counts use integers to allow negative load.
-/
namespace Mobile.Interlock

inductive Bank | X | B | Y
  deriving DecidableEq
open Bank

inductive V
  | x | y | h | u | v | site (r : Bank) (i : Nat) | outside (i : Nat)
  deriving DecidableEq
open V

def ctrl : Bank → V | X => x | B => h | Y => y

def len (a b : Nat) : Bank → Nat | X => b | B => a | Y => a

def port (p : V) := p = x ∨ p = y

inductive Edge : V → V → Prop
  | xy : Edge x y
  | xu : Edge x u
  | yu : Edge y u
  | hu : Edge h u
  | hv : Edge h v
  | uv : Edge u v
  | hx : Edge h (site X 0)
  | vb : Edge v (site B 0)
  | uy : Edge u (site Y 0)
  | line (r i) : Edge (site r i) (site r (i+1))
  | fan (r i) (he : i % 3 ≠ 1) : Edge (ctrl r) (site r i)
  | ext (p i) (hp : port p) : Edge p (outside i)
  | other (i j) : Edge (outside i) (outside j)

abbrev Placement := V → Int

structure Legal (a b : Nat) (s : Placement) : Prop where
  bit : ∀ p, 0 ≤ s p ∧ s p ≤ 1
  bound : ∀ r i, s (site r i) = 1 → i < 6 * len a b r
  indep : ∀ ⦃p q⦄, Edge p q → (∀ i, q ≠ outside i) → s p + s q ≤ 1

structure Slide (a b : Nat) (s t : Placement) (p q : V) : Prop where
  src : Legal a b s
  dst : Legal a b t
  adj : Edge p q ∨ Edge q p
  from_occ : s p = 1
  to_occ : t q = 1
  delta : ∀ z, t z - s z = (if z = q then 1 else 0) - (if z = p then 1 else 0)

variable {a b : Nat} {s t : Placement} {p q : V}

theorem Slide.rev (m : Slide a b s t p q) : Slide a b t s q p :=
  ⟨m.dst,m.src,m.adj.symm,m.to_occ,m.from_occ,fun z => by have := m.delta z; omega⟩

def count (s : Placement) (r : Bank) : Nat → Int
  | 0 => 0
  | n+1 => count s r n + s (site r n)

def excess (a b : Nat) (s : Placement) (r : Bank) :=
  count s r (6 * len a b r) - 2 * (len a b r : Int)

def load (a b : Nat) (s : Placement) :=
  excess a b s X + excess a b s B + excess a b s Y - (a : Int) +
    (s h + s u + s v - 1)

def head (a b : Nat) (s : Placement) : V :=
  if excess a b s X ≤ 0 then x else y

def capacity (a b : Nat) (p : V) : Int := if p = x then a else b

def Blocked (s : Placement) (p : V) : Prop :=
  ∃ (r : Bank) (i j : Nat), i ≠ j ∧ Edge p (site r i) ∧ Edge p (site r j) ∧
    s (site r i) = 1 ∧ s (site r j) = 1

theorem six (s : Placement) (r : Bank) (n : Nat) :
    count s r (6 * (n+1)) = count s r (6 * n) + s (site r (6*n)) +
    s (site r (6*n+1)) + s (site r (6*n+2)) + s (site r (6*n+3)) +
    s (site r (6*n+4)) + s (site r (6*n+5)) := by
  rw [show 6 * (n+1) = 6*n + 6 by omega]
  rfl

theorem excess_le (ls : Legal a b s) (r : Bank) : excess a b s r ≤ len a b r := by
  have hcount (n : Nat) : count s r (6*n) ≤ 3 * (n : Int) := by
    induction n with
    | zero => simp [count]
    | succ n ih =>
      rw [six]
      have := ls.indep (.line r (6*n)) (by simp)
      have := ls.indep (.line r (6*n+2)) (by simp)
      have := ls.indep (.line r (6*n+4)) (by simp)
      simp +arith at *; omega
  unfold excess
  have := hcount (len a b r)
  omega

theorem blocked (ls : Legal a b s) {r : Bank} (hr : 0 < excess a b s r) :
    Blocked s (ctrl r) := by
  apply Classical.byContradiction
  intro hn
  have triple (i : Nat) (hi : i % 3 = 0) :
      s (site r i) + s (site r (i+1)) + s (site r (i+2)) ≤ 1 := by
    have := ls.indep (.line r i) (by simp)
    have ll := ls.indep (.line r (i+1)) (by simp)
    simp +arith at ll
    have := ls.bit (site r (i+1))
    apply Classical.byContradiction
    intro he
    exact hn ⟨r,i,i+2,by omega,.fan r _ (by omega),.fan r _ (by omega),by omega,by omega⟩
  have hcount (n : Nat) : count s r (6*n) ≤ 2 * (n : Int) := by
    induction n with
    | zero => simp [count]
    | succ n ih =>
      rw [six]
      have := triple (6*n) (by omega)
      have := triple (6*n+3) (by omega)
      simp +arith at *; omega
  unfold excess at hr
  have := hcount (len a b r)
  omega

theorem Blocked.empty (hp : Blocked s p) (ls : Legal a b s) : s p = 0 := by
  obtain ⟨r,i,j,_,e,_,o,_⟩ := hp
  have := ls.indep e (by simp)
  have := ls.bit p
  omega

theorem Blocked.noInput (hq : Blocked s q) (m : Slide a b s t p q) : False := by
  obtain ⟨r,i,j,ne,e,f,o,l⟩ := hq
  have aux (k : Nat) (he : Edge q (site r k)) (hk : s (site r k) = 1) : site r k = p := by
    have := m.dst.indep he (by simp)
    have := m.to_occ
    have d := m.delta (site r k)
    split at d <;> split at d <;> first | assumption | omega
  exact ne (V.site.inj ((aux i e o).trans (aux j f l).symm)).2

theorem estimate (ls : Legal a b s) :
    load a b s ≤ excess a b s X + excess a b s B ∧
    load a b s ≤ excess a b s X + excess a b s Y := by
  have hb : excess a b s B ≤ a := excess_le ls B
  have hy : excess a b s Y ≤ a := excess_le ls Y
  have := ls.indep .hu (by simp)
  have := ls.indep .hv (by simp)
  have := ls.indep .uv (by simp)
  unfold load
  omega

def mark (r : Bank) : V → Int
  | site l _ => if l = r then 1 else 0
  | _ => 0

def partialMark (r : Bank) (n : Nat) : V → Int
  | site l k => if l = r ∧ k < n then 1 else 0
  | _ => 0

private theorem nextMark (r : Bank) (n : Nat) (p : V) :
    partialMark r (n+1) p = partialMark r n p + (if site r n = p then 1 else 0) := by
  cases p <;> simp [partialMark]
  grind

private theorem fullMark (ls : Legal a b s) (hp : s p = 1) (r : Bank) :
    partialMark r (6 * len a b r) p = mark r p := by
  cases p <;> simp [partialMark,mark]
  rename_i l k
  by_cases e : l = r
  · subst l; simp [ls.bound r k hp]
  · simp [e]

theorem Slide.excess_delta (m : Slide a b s t p q) (r : Bank) :
    excess a b t r - excess a b s r = mark r q - mark r p := by
  have aux (n : Nat) : count t r n - count s r n = partialMark r n q - partialMark r n p := by
    induction n with
    | zero => cases p <;> cases q <;> simp [count, partialMark]
    | succ n ih =>
      rw [count, count, nextMark, nextMark]
      have := m.delta (site r n)
      omega
  have hd := aux (6 * len a b r)
  rw [fullMark m.src m.from_occ, fullMark m.dst m.to_occ] at hd
  unfold excess
  omega

def interior : V → Int
  | site .. | h | u | v => 1
  | _ => 0

private theorem decompose (p : V) :
    interior p = mark X p + mark B p + mark Y p +
    (if h = p then 1 else 0) + (if u = p then 1 else 0) + (if v = p then 1 else 0) := by
  cases p <;> simp [interior,mark]
  rename_i r _
  cases r <;> decide

theorem Slide.load_delta (m : Slide a b s t p q) :
    load a b t - load a b s = interior q - interior p := by
  rw [decompose q, decompose p]
  have := m.excess_delta X
  have := m.excess_delta B
  have := m.excess_delta Y
  have := m.delta h
  have := m.delta u
  have := m.delta v
  unfold load
  omega

private theorem gain_X (m : Slide a b s t p q) (hgt : excess a b s X < excess a b t X) :
    p = h ∨ p = x := by
  have hp : mark X p < mark X q := by have := m.excess_delta X; omega
  rcases m.adj with e|e <;> cases e <;> simp [mark,ctrl] at *
  all_goals first | (rename_i r _ _; cases r <;> simp at *) | grind [mark,ctrl,port]

private theorem noFlip (m : Slide a b s t p q) (hs : 0 < load a b s)
    (hx : excess a b s X ≤ 0) : excess a b t X ≤ 0 := by
  apply Int.le_of_not_gt
  intro ht
  rcases gain_X m (by omega) with rfl|rfl
  · have hb : 0 < excess a b s B := by have := estimate m.src; omega
    have hh : s h = 0 := (blocked m.src hb).empty m.src
    have := m.from_occ
    omega
  · exact (blocked m.dst ht).noInput m.rev

theorem fixedHead (m : Slide a b s t p q) (hs : 0 < load a b s) (ht : 0 < load a b t) :
    head a b s = head a b t := by
  unfold head
  have := noFlip m hs
  have := noFlip m.rev ht
  split <;> split <;> first | rfl | omega

def opposite (p : V) := if p = x then y else x

theorem blockedOpposite (ls : Legal a b s) (hs : 0 < load a b s) :
    Blocked s (opposite (head a b s)) := by
  have := estimate ls
  unfold head
  split
  · exact blocked (r := Y) ls (by omega)
  · exact blocked (r := X) ls (by omega)


/-- A load loss exits through the head and the old load is within capacity.
For a gain, apply this to the reversed slide. -/
theorem output (m : Slide a b s t p q) (hs : 0 < load a b s) (dec : load a b t < load a b s) :
    q = head a b s ∧ load a b s ≤ capacity a b q := by
  have pq : interior q < interior p := by have := m.load_delta; omega
  have hport : port q := by
    rcases m.adj with e|e <;> cases e <;> simp [interior,port,ctrl] at *
    all_goals grind [ctrl,interior,port]
  have est := estimate m.src
  rcases hport with rfl|rfl
  · have hx : excess a b s X ≤ 0 :=
      Int.le_of_not_gt fun hpos => (blocked m.src hpos).noInput m
    have hy : excess a b s Y ≤ a := excess_le m.src Y
    simp [head,capacity,hx]
    omega
  · have hy : excess a b s Y ≤ 0 :=
      Int.le_of_not_gt fun hpos => (blocked m.src hpos).noInput m
    have hx : excess a b s X ≤ b := excess_le m.src X
    have hpos : ¬excess a b s X ≤ 0 := by omega
    simp [head,capacity,hpos]
    omega

inductive Walk (a b : Nat) (s : Placement) : Placement → Prop
  | start : Walk a b s s
  | step {r t p q} : Walk a b s r → Slide a b r t p q → Walk a b s t

def Safe (a b : Nat) (s : Placement) :=
  0 < load a b s → load a b s ≤ capacity a b (head a b s)

/-- In particular, this starts at *either* full placement. -/
theorem arbitrarySlides (w : Walk a b s t) (ls : Legal a b s) (hs : Safe a b s)
    (ht : 0 < load a b t) :
    Blocked t (opposite (head a b t)) ∧ load a b t ≤ capacity a b (head a b t) := by
  induction w with
  | start => exact ⟨blockedOpposite ls ht, hs ht⟩
  | @step r t p q _ m ih =>
    refine ⟨blockedOpposite m.dst ht, ?_⟩
    by_cases hlt : load a b r < load a b t
    · obtain ⟨e,hc⟩ := output m.rev ht hlt
      rw [← e]; exact hc
    · have hr : 0 < load a b r := by omega
      rw [← fixedHead m hr ht]
      have := (ih hr).2
      omega


/-! ## The prescribed placements -/

/-- Each six-site block has pattern 010010, 010101 or 000010. -/
def pattern (k : Nat) (e : Int) (i : Nat) : Int :=
  if i ≥ 6*k then 0 else
  if i % 6 = 1 ∧ -(e) ≤ (i / 6 : Nat) then 1 else
  if i % 6 = 4 ∧ e ≤ (i / 6 : Nat) then 1 else
  if (i % 6 = 3 ∨ i % 6 = 5) ∧ (i / 6 : Nat) < e then 1 else 0

theorem pattern_bit (k : Nat) (e : Int) (i : Nat) :
    0 ≤ pattern k e i ∧ pattern k e i ≤ 1 := by
  unfold pattern
  repeat' split
  all_goals decide

theorem first_empty (k : Nat) (e : Int) : pattern k e 0 = 0 := by
  simp [pattern]

theorem usual (k i : Nat) (hi : i % 3 ≠ 1) : pattern k 0 i = 0 := by
  unfold pattern
  repeat' split
  all_goals omega

theorem pattern_adj (k : Nat) (e : Int) (i : Nat) :
    pattern k e i + pattern k e (i+1) ≤ 1 := by
  unfold pattern
  repeat' split
  all_goals omega

private theorem pattern_six (k n : Nat) (e : Int) (hn : n < k) :
    pattern k e (6*n) + pattern k e (6*n+1) + pattern k e (6*n+2) +
      pattern k e (6*n+3) + pattern k e (6*n+4) + pattern k e (6*n+5) =
      2 + (if (n : Int) < e then 1 else if (n : Int) < -e then -1 else 0) := by
  have eq (i : Nat) (hi : i < 6) : (6*n+i) % 6 = i ∧ (6*n+i)/6 = n ∧ ¬6*n+i ≥ 6*k := by omega
  have a0 := eq 0 (by decide)
  rw [Nat.add_zero] at a0
  simp only [pattern, a0.1, a0.2.1, a0.2.2, eq 1 (by decide), eq 2 (by decide),
    eq 3 (by decide), eq 4 (by decide), eq 5 (by decide)]
  simp
  repeat' split
  all_goals omega

theorem pattern_excess (a b : Nat) (s : Placement) (r : Bank) (e : Int)
    (lo : -(len a b r : Int) ≤ e) (hi : e ≤ len a b r)
    (pat : ∀ i, s (site r i) = pattern (len a b r) e i) :
    excess a b s r = e := by
  have hc (n : Nat) (hn : n ≤ len a b r) :
      count s r (6*n) = 2 * (n : Int) + min (n : Int) (max e 0) - min (n : Int) (max (-e) 0) := by
    induction n with
    | zero => rw [count]; omega
    | succ n ih =>
      rw [six]
      simp only [pat]
      have hh := pattern_six (len a b r) n e (by omega)
      have := ih (by omega)
      split at hh <;> first | omega | split at hh <;> omega
  unfold excess
  have := hc (len a b r) (Nat.le_refl _)
  omega


structure Plan where
  ex : Int
  eb : Int
  ey : Int
  token : Option V

def Plan.e (c : Plan) : Bank → Int | X => c.ex | B => c.eb | Y => c.ey

def Plan.ok (a b : Nat) (c : Plan) : Prop :=
  -(b : Int) ≤ c.ex ∧ c.ex ≤ b ∧ -(a : Int) ≤ c.eb ∧ c.eb ≤ a ∧
  -(a : Int) ≤ c.ey ∧ c.ey ≤ a ∧
  (c.token = none ∨ c.token = some v ∨ c.token = some u ∨
    c.token = some x ∧ c.ex = 0 ∨ c.token = some y ∧ c.ey = 0)

def place (a b : Nat) (c : Plan) : Placement
  | site r i => pattern (len a b r) (c.e r) i
  | p => if c.token = some p then 1 else 0

variable {c d : Plan}

theorem Plan.ok.legal (hc : c.ok a b) : Legal a b (place a b c) := by
  have hh : c.token ≠ some h := by unfold Plan.ok at hc; grind
  have hx : c.token = some x → c.ex = 0 := by unfold Plan.ok at hc; grind
  have hy : c.token = some y → c.ey = 0 := by unfold Plan.ok at hc; grind
  constructor
  · intro p
    cases p <;> simp only [place]
    all_goals first | exact pattern_bit .. | split <;> decide
  · intro r i he
    simp only [place, pattern] at he
    split at he <;> omega
  · intro p q edge hq
    cases edge with
    | ext _ i _ | other _ i => exact False.elim (hq i rfl)
    | line r i => exact pattern_adj ..
    | fan r i hi =>
      have := (pattern_bit (len a b r) (c.e r) i).2
      cases r <;> simp only [ctrl,place,Plan.e] at *
      · split
        · rename_i hcx; rw [hx hcx, usual _ _ hi]; decide
        · omega
      · simp [hh,this]
      · split
        · rename_i hcy; rw [hy hcy, usual _ _ hi]; decide
        · omega
    | _ => simp only [place,first_empty]; grind

theorem Plan.ok.excess_eq (hc : c.ok a b) (r : Bank) :
    excess a b (place a b c) r = c.e r := by
  refine pattern_excess a b _ r _ ?_ ?_ (fun _ => rfl)
  all_goals cases r <;> simp only [Plan.e,len] <;> unfold Plan.ok at hc <;> omega

theorem Plan.ok.load_eq (hc : c.ok a b) :
    load a b (place a b c) = c.ex + c.eb + c.ey - a +
      ((if c.token = some u ∨ c.token = some v then 1 else 0) - 1) := by
  simp only [load, hc.excess_eq,Plan.e,place]
  unfold Plan.ok at hc
  grind

def Clear (s : Placement) (p : V) :=
  ∀ q, interior q = 1 → (Edge p q ∨ Edge q p) → s q = 0

theorem clearX (hc : c.ex = 0) (hu : c.token ≠ some u) : Clear (place a b c) x := by
  generalize he : x = p
  rintro q hq (e|e) <;> cases e <;> simp_all [interior,place]
  all_goals rename_i r i hi; cases r <;> simp_all [ctrl,Plan.e,usual]

theorem clearY (hc : c.ey = 0) (hu : c.token ≠ some u) : Clear (place a b c) y := by
  generalize he : y = p
  rintro q hq (e|e) <;> cases e <;> simp_all [interior,place]
  all_goals rename_i r i hi; cases r <;> simp_all [ctrl,Plan.e,usual]

def neutral (a : Nat) : Plan := ⟨0,a,0,some v⟩
def fullX (a : Nat) : Plan := ⟨0,a,a,some v⟩
def fullY (a b : Nat) : Plan := ⟨b,a,0,some v⟩

theorem neutral_spec (a b : Nat) :
    let s := place a b (neutral a)
    Legal a b s ∧ load a b s = 0 ∧ Clear s x ∧ Clear s y := by
  have hc : (neutral a).ok a b := by simp [Plan.ok,neutral]
  exact ⟨hc.legal, by rw [hc.load_eq]; simp [neutral], clearX rfl (by simp [neutral]), clearY rfl (by simp [neutral])⟩

theorem fullX_spec (a b : Nat) :
    let s := place a b (fullX a)
    Legal a b s ∧ load a b s = a ∧ Clear s x ∧ head a b s = x ∧ Safe a b s := by
  have hc : (fullX a).ok a b := by simp [Plan.ok,fullX]
  refine ⟨hc.legal, ?_, clearX rfl (by simp [fullX]), ?_, ?_⟩
  all_goals simp [Safe,head,capacity,hc.load_eq,hc.excess_eq,Plan.e]; simp [fullX] <;> omega

theorem fullY_spec (a b : Nat) (hb : 0 < b) :
    let s := place a b (fullY a b)
    Legal a b s ∧ load a b s = b ∧ Clear s y ∧ head a b s = y ∧ Safe a b s := by
  have hc : (fullY a b).ok a b := by simp [Plan.ok,fullY]
  refine ⟨hc.legal, ?_, clearY rfl (by simp [fullY]), ?_, ?_⟩
  all_goals simp [Safe,head,capacity,hc.load_eq,hc.excess_eq,Plan.e]; simp [fullY,hb] <;> omega


/-! ## The loading schedule

`Schedule` makes redistribution on W and Z, and supply from the private path,
explicit macro operations. Its index counts the number of supplied tokens.
The two moves after each supply are concrete slides. Turning the W, Z and
private-path operations into slide sequences requires the path lemma and an
embedding of those paths, which this file does not establish.
-/

def OnW (c : Plan) := c.token = some v ∨ c.token = some u ∨ c.token = none

inductive Schedule (a b : Nat) (z : V) : Nat → Placement → Prop
  | start : Schedule a b z 0 (place a b (neutral a))
  | w {n c d} : Schedule a b z n (place a b c) → c.ok a b → d.ok a b →
      OnW c → OnW d → c.ex = d.ex →
      load a b (place a b c) = load a b (place a b d) → Schedule a b z n (place a b d)
  | zPath {n c d} : Schedule a b z n (place a b c) → c.ok a b → d.ok a b →
      c.token = some u → d.token = some u → c.eb = 0 → d.eb = 0 →
      load a b (place a b c) = load a b (place a b d) → Schedule a b z n (place a b d)
  | supply {n s t} : Schedule a b z n s → port z → Clear s z →
      s x = 0 → s y = 0 → Legal a b t →
      (∀ r, t r = s r + if r = z then 1 else 0) → Schedule a b z (n+1) t
  | slide {n s t p q} : Schedule a b z n s → Slide a b s t p q →
      (p = z ∧ q = u ∨ p = u ∧ q = v) → Schedule a b z n t

variable {z : V} {n : Nat}

private theorem moveToken (adj : Edge p q) (hp : p = x ∨ p = y ∨ p = u)
    (hq : q = u ∨ q = v) (src : ({c with token := some p} : Plan).ok a b)
    (dst : ({c with token := some q} : Plan).ok a b) :
    Slide a b (place a b {c with token := some p}) (place a b {c with token := some q}) p q := by
  refine ⟨src.legal,dst.legal,.inl adj,?_,?_,?_⟩
  · rcases hp with rfl|rfl|rfl <;> simp [place]
  · rcases hq with rfl|rfl <;> simp [place]
  · intro r
    cases r <;> simp only [place] <;> first | grind | (rename_i l i; cases l <;> simp [Plan.e] <;> grind)

private theorem addToken (prev : Schedule a b z n (place a b c))
    (ok : c.ok a b) (tok : c.token = some v) (good : d.ok a b)
    (endTok : d.token = some v) (ex : c.ex = d.ex)
    (raise : d.eb + d.ey = c.eb + c.ey + 1)
    (ready : z = x ∧ d.ex = 0 ∨ z = y ∧ d.ey = 0) :
    Schedule a b z (n+1) (place a b d) := by
  have noneOk : ({d with token := none} : Plan).ok a b := by
    unfold Plan.ok at *; grind
  have po : port z := by unfold port; grind
  have zOk : ({d with token := some z} : Plan).ok a b := by
    unfold Plan.ok at *; grind
  have uOk : ({d with token := some u} : Plan).ok a b := by
    unfold Plan.ok at *; grind
  have vOk : ({d with token := some v} : Plan).ok a b := by
    unfold Plan.ok at *; grind
  have prep := prev.w ok noneOk (.inl tok) (.inr (.inr rfl)) ex (by
    rw [ok.load_eq, noneOk.load_eq]
    simp [tok]; omega)
  have sup := prep.supply po (by
    rcases ready with ⟨rfl,he⟩|⟨rfl,he⟩
    · exact clearX he (by simp)
    · exact clearY he (by simp)) (by simp [place]) (by simp [place]) zOk.legal (by
      intro r
      rcases po with rfl|rfl <;> cases r <;> simp [place]
      all_goals rename_i l i; cases l <;> rfl)
  have zu : Edge z u := by rcases po with rfl|rfl; exact .xu; exact .yu
  have atU := sup.slide (moveToken (c := d) zu (by unfold port at po; grind) (.inl rfl) zOk uOk)
    (.inl ⟨rfl,rfl⟩)
  have atV := atU.slide (moveToken (c := d) .uv (.inr (.inr rfl)) (.inr rfl) uOk vOk)
    (.inr ⟨rfl,rfl⟩)
  rw [← endTok] at atV
  exact atV


theorem loadX (a b : Nat) : Schedule a b x a (place a b (fullX a)) := by
  have aux (i : Nat) (hi : i ≤ a) : Schedule a b x i (place a b ⟨0,a,i,some v⟩) := by
    induction i with
    | zero => exact .start
    | succ i ih =>
      refine addToken (ih (by omega)) ?_ rfl ?_ rfl rfl ?_ (.inl ⟨rfl,rfl⟩)
      all_goals simp [Plan.ok] <;> omega
  exact aux a (Nat.le_refl _)

theorem loadY (a b : Nat) (hb : b ≤ 2*a) :
    Schedule a b y b (place a b (fullY a b)) := by
  let c₁ : Plan := ⟨0,0,a,some u⟩
  let c₂ : Plan := ⟨b,0,(a : Int)-b,some u⟩
  let row (i : Nat) : Plan := ⟨b,(a : Int)-b+i,0,some v⟩
  have origin : Schedule a b y 0 (place a b (neutral a)) := .start
  have ok₀ : (neutral a).ok a b := by simp [Plan.ok,neutral]
  have ok₁ : c₁.ok a b := by simp [Plan.ok,c₁]
  have ok₂ : c₂.ok a b := by simp [Plan.ok,c₂]; omega
  have ok (i : Nat) (hi : i ≤ b) : (row i).ok a b := by simp [Plan.ok,row]; omega
  have w := origin.w ok₀ ok₁ (.inl rfl) (.inr (.inl rfl)) rfl (by
    rw [ok₀.load_eq,ok₁.load_eq]; simp [neutral,c₁])
  have zz := w.zPath ok₁ ok₂ rfl rfl rfl rfl (by
    rw [ok₁.load_eq,ok₂.load_eq]; simp [c₁,c₂]; omega)
  have aux (i : Nat) (hi : i ≤ b) : Schedule a b y i (place a b (row i)) := by
    induction i with
    | zero =>
      exact zz.w ok₂ (ok 0 (by omega)) (.inr (.inl rfl)) (.inl rfl) rfl (by
        rw [ok₂.load_eq,(ok 0 (by omega)).load_eq]; simp [c₂,row])
    | succ i ih =>
      exact addToken (ih (by omega)) (ok i (by omega)) rfl (ok _ hi) rfl rfl
        (by simp [row]; omega) (.inr ⟨rfl,rfl⟩)
  have e : row b = fullY a b := by simp [row, fullY] <;> omega
  rw [← e]
  exact aux b (Nat.le_refl _)

end Mobile.Interlock
