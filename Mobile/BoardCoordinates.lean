module
public import Mobile.BoardBack

@[expose] public section
/-! # Exact coordinate correspondence and word reachability on the board -/
namespace Mobile.Physical
open Score Zigzag
variable {P : Program} {D : Int} {pad : Bits} {z y : Z} {s : Config P}

/-- Padding fixes bits outside the finite channel interval. No move can
change such a bit. The compiled input uses a common padding at both ends. -/
def coords (large : Large P D) (bits : ∀ j, P.mutableBit j)
    (off : P.other = other P D) (pad : Bits) : Coordinates P.scan (board P D large) where
  matchesState := Represents P D pad
  forward := forward large off
  backward := backward large bits off

theorem read_unique (large : Large P D) (r : Represents P D pad z s)
    (u : Represents P D pad y s) : z = y := by
  have eq (k : Int) (lo : 0 ≤ k) (hi : k ≤ P.scan.last) : sel z k = sel y k := by
    let x : V P := ⟨(k,sel z k),r.wf.site k lo hi⟩
    have e : (board P D large).Available (arrows P z) x :=
      (available_iff large r.wf x).mpr rfl
    rw [←r.orient,u.orient] at e
    exact ((available_iff large u.wf x).mp e).symm
  have location := r.pos.symm.trans u.pos
  have i : z.i = y.i := congrArg Prod.fst location
  have v : z.v = y.v := depth_inj (congrArg Prod.snd location)
  have h : z.h = y.h := by
    have mark := r.wf.marker
    have a : sel y z.h = 0 := by rw [← eq _ mark.1 mark.2]; exact sel_marker r.wf
    have := r.wf.parity
    rcases sel_zero a with e|e <;> omega
  have tape : z.w = y.w := by
    funext j
    by_cases ch : Channel P.scan j
    · unfold Channel at ch
      by_cases side : onR z.h z.i j
      · have d := eq (j-1) (by omega) (by omega)
        rw [sel_R r.wf side,sel_R u.wf (by rwa [← h,← i])] at d
        exact rdepth_inj d
      · have d := eq (j+1) (by omega) (by omega)
        have side' : ¬onR y.h y.i j := by rwa [←h,←i]
        rw [sel_L r.wf side,sel_L u.wf side'] at d
        have nz : z.w j ≠ none := fun e => side (r.wf.pending j e)
        have ny : y.w j ≠ none := fun e => side' (u.wf.pending j e)
        obtain ⟨a,ea⟩ := Option.ne_none_iff_exists'.mp nz
        obtain ⟨b,eb⟩ := Option.ne_none_iff_exists'.mp ny
        cases a <;> cases b <;> simp [ldepth,ea,eb] at d ⊢
    · rw [r.wf.fixed j ch,u.wf.fixed j ch]
  cases z; cases y
  simp_all

theorem exact_state (large : Large P D) (bits : ∀ j, P.mutableBit j)
    (off : P.other = other P D) (r : Represents P D pad z s) :
    (coords large bits off pad).Exact z s := by
  refine ⟨r,?_,fun _ f => read_unique large f r⟩
  intro t u
  change Represents P D pad z t at u
  exact u.same.symm.trans r.same

def start (x : Bits) := endpoint (0,x)

theorem start_ok (P : Program) (x : Bits) : WF P x (start x) := by
  have := P.scan.length
  constructor <;> simp [start,endpoint,vertex,depth,Allowed,fill] <;> omega

def init (P : Program) (D : Int) (x : Bits) : Config P := physical D (start_ok P x)

theorem init_cash (large : Large P D) (x : Bits) :
    3*D < cash P D (start x) ∧ cash P D (start x) < 5*D := by
  have term_eq : term P D 0 1 (fill x) = raw P 0 1 (fill x) := by
    funext k; simp [term,raw,fill]
  have ne : (1:Int) ≠ P.scan.last := by have := P.scan.length; omega
  have e : cash P D (start x) = 4*D + U P (start x) := by
    simp [cash,start,endpoint,vertex,depth,outside,U,term_eq,value,ne]
    omega
  have := raw_margin large (start x)
  omega

theorem init_q (large : Large P D) (x : Bits) :
    ((init P D x).q:Int) = cash P D (start x) := by
  have := init_cash large x
  have := large.pos
  simp only [init,physical]
  omega

theorem init_rep (large : Large P D) (x : Bits)
    (agree : ∀ j, ¬Channel P.scan j → x j = pad j) :
    Represents P D pad (start x) (init P D x) := by
  refine ⟨?_,rfl,rfl,init_q large x⟩
  obtain ⟨a,b,c,_,e⟩ := start_ok P x
  exact ⟨a,b,c,fun j out => congrArg some (agree j out),e⟩

theorem init_available (large : Large P D) (x : Bits) :
    (board P D large).Available (init P D x).h (init P D x).v :=
  (init_rep (pad := x) large x (by simp)).available large

theorem exact_init (large : Large P D) (bits : ∀ j, P.mutableBit j)
    (off : P.other = other P D) (x : Bits) (agree : ∀ j, ¬Channel P.scan j → x j = pad j) :
    (coords large bits off pad).Exact (start x) (init P D x) :=
  exact_state large bits off (init_rep large x agree)

variable {H : Words.Digraph} [DecidableRel H] {q n : Nat}

/-- Input assignment at the left end. -/
def initialBits (A : Encoding H q n P) (u : Words.Word) : Bits :=
  A.pack (Realize.write u (Realize.blank u))

theorem common_padding (A : Encoding H q n P) (u v : Words.Word)
    (lu : u.length = n) (lv : v.length = n) (j : Int) (outside : ¬Channel P.scan j) :
    initialBits A u j = initialBits A v j := by
  by_contra diff
  apply outside
  have eq : (Realize.write u (Realize.blank u)).map Layout.Bits.lower =
      (Realize.write v (Realize.blank v)).map Layout.Bits.lower := by
    rw [Realize.write_lower (by simp [Realize.blank]),Realize.write_lower (by simp [Realize.blank])]
    simp [Realize.blank,lu,lv]
  exact (A.odd _ _ ((Encoding.size_initial u).trans lu)
    eq j diff).1

theorem word_board (large : Large P D) (bits : ∀ j, P.mutableBit j)
    (off : P.other = other P D) (A : Encoding H q n P)
    (hq : 0 < q) (u v : Words.Word) (hu : Words.Valid q H none u)
    (hv : Words.Valid q H none v) (lu : u.length = n) (lv : v.length = n) :
    Relation.ReflTransGen (Words.Change q H) u v ↔
      (board P D large).Walk (init P D (initialBits A u)) (init P D (initialBits A v)) := by
  have a := exact_init (pad := initialBits A u) large bits off (initialBits A u) (by simp)
  have b := exact_init large bits off (initialBits A v) (common_padding A v u lv lu)
  exact (A.word_iff_zigzag hq u v hu hv lu lv).trans
    ((coords large bits off _).walk_iff a.1 b)

end Mobile.Physical
