module
public import Std

@[expose] public section
/-!
# Binary scan (Section 3.2)

A block is the list of tests **after** its opening boundary. Its entries
describe already chosen symbols. An unset bit or a forced dummy is a
'skip'. There is a final zero boundary, with an optional inert dummy.
The theorem works for any placement of dummies. The allowed record alphabet
is left to the caller, since the argument uses only bounds on the letters.

'passes' computes the initial score from the left labels and checks every
test by adding its right-minus-left jump. 'compatible' requires a chain
of overlapping records from 0, with correct copies and at most one erasure.
-/

namespace Mobile.Scan

inductive Test where
  | pick (a w : Int)
  | copy (d : Int)
  | skip

open Test
abbrev Block := List Test

def picks : Block → List (Int × Int)
  | [] => []
  | pick a w :: t => (a,w) :: picks t
  | copy _ :: t => picks t
  | skip :: t => picks t

def copies : Block → List Int
  | [] => []
  | copy d :: t => d :: copies t
  | _ :: t => copies t

/-- Records at target d precede its copy slot. Each copy slot occurs at
most once, and the letters are in range. -/
structure Ordered (q : Int) (t : Block) : Prop where
  bounds : ∀ a w, (a,w) ∈ picks t → 0 ≤ a ∧ a < q ∧ 0 ≤ w ∧ w < q
  cb : ∀ d ∈ copies t, 0 ≤ d ∧ d < q
  increasing : (copies t).Pairwise (· < ·)
  order : ∀ l d r, t = l ++ copy d :: r →
    (∀ a w, (a,w) ∈ picks l → w ≤ d) ∧ (∀ a w, (a,w) ∈ picks r → d < w)

/-- M is the paper's B/N. Column 2 of the label table. -/
def threshold (N M : Int) : Test → Int
  | pick a _ => 3*N*a - N*M
  | copy d => 3*N*d
  | skip => -(N*M)

/-- Column 3 divided by N. -/
def jump (M : Int) : Test → Int
  | pick a w => M + 3*(w-a)
  | _ => 0

def average : Test → Int
  | pick _ w => 3*w
  | copy _ => 1
  | skip => 0

def left (N i j μ : Int) := μ - (N-i)*j
def right (i j μ : Int) := μ + i*j

theorem labelEquations (N i j μ : Int) :
    right i j μ - left N i j μ = N*j ∧
    i * left N i j μ + (N-i) * right i j μ = N*μ := by
  unfold left right
  grind only

def total {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: xs => f x + total f xs

theorem total_append {α : Type} (f : α → Int) (l r : List α) :
    total f (l ++ r) = total f l + total f r := by
  induction l with
  | nil => simp [total]
  | cons _ _ ih => simp [total, ih, Int.add_assoc]

/-- Every block begins with an implicit opening test of jump -M and mean -1. -/
def delta (M : Int) (t : Block) := -M + total (jump M) t
def mean (t : Block) := -1 + total average t
def advance (N M b : Int) (t : Block) := b + N * delta M t

/-- Per-position payment test with the running score before the position. -/
def tests (N M b : Int) (t : Block) : Prop :=
  ∀ l x r, t = l ++ x :: r →
    threshold N M x ≤ b - N*M + N * total (jump M) l

def run (N M : Int) : Int → List Block → Prop
  | b, [] => 0 ≤ b
  | b, t :: ts => 0 ≤ b ∧ tests N M b t ∧ run N M (advance N M b t) ts

/-- Sum of left labels. The number of boundaries still to come after the
opening test, N-i, is exactly the number of blocks remaining including t. -/
def initial (M : Int) : List Block → Int
  | [] => 1
  | t :: ts => initial M ts + left (ts.length+1 : Int) 0 (-M) (-1) +
    total (fun x => left (ts.length+1 : Int) 0 (jump M x) (average x)) t

def passes (N M : Int) (ts : List Block) : Prop := run N M (initial M ts) ts

def boundarySum (N M : Int) : Int → List Block → Int
  | b, [] => b
  | b, t :: ts => b + boundarySum N M (advance N M b t) ts

def offset (t : Block) := (copies t).length - (1 : Int)
def target (t : Block) := total Prod.snd (picks t)

def linked : Int → List Block → Prop
  | _, [] => True
  | p, t :: ts => ∃ w, picks t = [(p,w)] ∧ (∀ d ∈ copies t, d = w) ∧ linked w ts

def compatible (ts : List Block) : Prop :=
  linked 0 ts ∧ -1 ≤ total offset ts ∧ total offset ts ≤ 0

private theorem left_total (M k : Int) (t : Block) :
    total (fun x => left k 0 (jump M x) (average x)) t =
    total average t - k * total (jump M) t := by
  induction t with
  | nil => simp [total]
  | cons _ _ ih =>
    simp only [total, ih]
    unfold left
    grind only

private theorem weighted (N M b : Int) (ts : List Block) :
    boundarySum N M b ts = (ts.length + 1 : Int)*b +
      N * (1 + total mean ts - initial M ts) := by
  induction ts generalizing b with
  | nil => simp [boundarySum, initial, total]
  | cons t ts ih =>
    simp only [boundarySum, ih, total, initial, left_total, List.length_cons,
      Int.natCast_add, Int.cast_ofNat_Int]
    unfold advance left mean delta
    grind only

private theorem mean_eq (t : Block) : mean t = 3 * target t + offset t := by
  unfold mean target offset
  induction t with
  | nil => simp [copies, picks, total]
  | cons x t ih =>
    cases x <;> simp [total, picks, copies, average] <;> omega

private theorem means (ts : List Block) :
    total mean ts = 3 * total target ts + total offset ts := by
  induction ts with
  | nil => simp [total]
  | cons t ts ih => simp only [total, mean_eq, ih]; omega

theorem boundary_identity (M : Int) (ts : List Block) (N : Int)
    (hn : N = ts.length + (1 : Int)) :
    boundarySum N M (initial M ts) ts =
      3 * N * total target ts + N * (1 + total offset ts) := by
  rw [weighted, means, ← hn]
  grind only


def size (t : Block) : Int := t.length

private theorem average_bound (q : Int) (hq : 0 < q) (t : Block)
    (ht : ∀ a w, (a,w) ∈ picks t → 0 ≤ a ∧ a < q ∧ 0 ≤ w ∧ w < q) :
    total average t ≤ 3*q * size t := by
  unfold size
  induction t with
  | nil => simp [total]
  | cons x t ih =>
    cases x <;> simp only [picks, List.mem_cons] at ht
    · rename_i a w
      have ha := ht a w (.inl rfl)
      have := ih (fun a w h => ht a w (.inr h))
      simp [total, average, Int.mul_add]
      omega
    · have := ih ht
      simp [total, average, Int.mul_add]
      omega
    · have := ih ht
      simp [total, average, Int.mul_add]
      omega

private theorem means_bound (q : Int) (hq : 0 < q) (ts : List Block)
    (ht : ∀ t ∈ ts, Ordered q t) :
    total mean ts ≤ 3*q * total size ts := by
  induction ts with
  | nil => simp [total]
  | cons t ts ih =>
    have := ih (fun x hx => ht x (List.mem_cons_of_mem _ hx))
    have := average_bound q hq t (ht t (by simp)).bounds
    simp only [total, Int.mul_add, mean]
    omega

private theorem bsum_bound (N M m q : Int) (ts : List Block)
    (hn : N = ts.length + (1 : Int)) (hq : 0 < q)
    (hm : M = 6*q*(m+1)) (hsize : total size ts ≤ m) (ht : ∀ t ∈ ts, Ordered q t) :
    2 * boundarySum N M (initial M ts) ts < N*M := by
  rw [weighted, ← hn]
  have h := means_bound q hq ts ht
  have := Int.mul_le_mul_of_nonneg_left hsize (show 0 ≤ 3*q by omega)
  have he : 2 * (1 + total mean ts) < M := by grind only
  have := Int.mul_lt_mul_of_pos_left he (show 0 < N by omega)
  grind only

private theorem bsum_nonneg (N M b : Int) (ts : List Block) (h : run N M b ts) :
    0 ≤ b ∧ b ≤ boundarySum N M b ts := by
  induction ts generalizing b with
  | nil => simpa [run, boundarySum] using h
  | cons t ts ih =>
    rw [run] at h
    have := ih _ h.2.2
    rw [boundarySum]
    omega

def recJump (M : Int) (p : Int × Int) := M + 3 * (p.2-p.1)

theorem jump_eq (M : Int) (t : Block) :
    total (jump M) t = total (recJump M) (picks t) := by
  induction t with
  | nil => simp [total, picks]
  | cons x t ih => cases x <;> simp [picks, jump, total, ih, recJump]

private theorem jump_nonneg (q M : Int) (hm : 12*q ≤ M) (_hq : 0 < q)
    (rs : List (Int × Int)) (h : ∀ a w, (a,w) ∈ rs → 0 ≤ a ∧ a < q ∧ 0 ≤ w ∧ w < q) :
    0 ≤ total (recJump M) rs := by
  induction rs with
  | nil => simp [total]
  | cons p rs ih =>
    have := h p.1 p.2 (by simp)
    have := ih (fun a w hw => h a w (List.mem_cons_of_mem _ hw))
    rw [total]
    unfold recJump at *
    omega

/-- Two picks alone would supply too much budget to the next boundary. -/
private theorem unique (N M q b : Int) (hn : 0 < N) (hm : 12*q ≤ M) (hq : 0 < q)
    (t : Block) (ht : Ordered q t)
    (hb : 0 ≤ b) (hb' : 2*b < N*M)
    (he : 0 ≤ advance N M b t) (he' : 2 * advance N M b t < N*M) :
    ∃ a w, picks t = [(a,w)] := by
  have h := ht.bounds
  unfold advance delta at he he'
  rw [jump_eq] at he he'
  cases hx : picks t with
  | nil => rw [hx, total, Int.add_zero, Int.mul_neg] at he; omega
  | cons p ps =>
    cases ps with
    | nil => exact ⟨p.1, p.2, rfl⟩
    | cons s rs =>
      rw [hx] at h he'
      have := h p.1 p.2 (by simp)
      have := h s.1 s.2 (by simp)
      have := jump_nonneg q M hm hq rs (fun a w hw => h a w (by simp [hw]))
      have hl : M ≤ 2 * (-M + total (recJump M) (p :: s :: rs)) := by
        simp only [total, recJump]
        unfold recJump at *
        omega
      have := Int.mul_le_mul_of_nonneg_left hl (Int.le_of_lt hn)
      grind only

private theorem picks_append (l r : Block) : picks (l ++ r) = picks l ++ picks r := by
  induction l with
  | nil => simp [picks]
  | cons x t ih => cases x <;> simp [picks, ih]

private theorem copy_mem (d : Int) (t : Block) :
    d ∈ copies t ↔ ∃ l r, t = l ++ copy d :: r := by
  have : d ∈ copies t ↔ copy d ∈ t := by
    induction t with
    | nil => simp [copies]
    | cons x t ih => cases x <;> simp [copies, ih]
  rw [this, List.mem_iff_append]

private theorem singletonSplit {a w : Int} {t : Block} (h : picks t = [(a,w)]) :
    ∃ l r, t = l ++ pick a w :: r ∧ picks l = [] := by
  induction t with
  | nil => simp [picks] at h
  | cons x t ih =>
    cases x with
    | pick u v =>
      simp [picks] at h
      exact ⟨[], t, by simp [h], rfl⟩
    | copy d =>
      obtain ⟨l,r,he,hl⟩ := ih h
      exact ⟨copy d :: l,r, by simp [he], hl⟩
    | skip =>
      obtain ⟨l,r,he,hl⟩ := ih h
      exact ⟨skip :: l,r, by simp [he], hl⟩


private theorem advance_eq (N M b : Int) {t : Block} {a w : Int}
    (h : picks t = [(a,w)]) :
    advance N M b t = b - 3*N*a + 3*N*w := by
  unfold advance delta
  simp [jump_eq, h, total, recJump]
  grind only

private theorem tested (N M q b : Int) (hn : 0 < N)
    (t : Block) (ht : Ordered q t) (hb : 2*b < N*M) (hb' : 0 ≤ b)
    (hx : tests N M b t) {a w : Int} (hp : picks t = [(a,w)]) :
    3*N*a ≤ b ∧ ∀ d ∈ copies t, w ≤ d ∧ 3*N*d ≤ advance N M b t := by
  constructor
  · obtain ⟨l,r,he,hl⟩ := singletonSplit hp
    have := hx l _ r he
    simp [threshold, jump_eq, hl, total] at this
    omega
  · intro d hd
    have hd0 := Int.mul_nonneg (show 0 ≤ 3*N by omega) (ht.cb d hd).1
    obtain ⟨l,r,he⟩ := (copy_mem d t).mp hd
    have hh := hx l _ r he
    rw [threshold, jump_eq] at hh
    rw [he, picks_append, picks] at hp
    rcases List.append_eq_singleton_iff.mp hp with ⟨hl,_⟩ | ⟨hl,_⟩
    · simp [hl, total] at hh; omega
    · refine ⟨(ht.order l d r he).1 a w (by simp [hl]), ?_⟩
      unfold advance delta
      rw [jump_eq, he, picks_append, picks, hp]
      rw [hl] at hh
      grind only

private theorem pass_of_link (N M q S : Int) (hn : 0 < N) (hm : 0 < M) (hs : 0 ≤ S)
    (t : Block) (ht : Ordered q t) {a w : Int}
    (hp : picks t = [(a,w)]) (hc : ∀ d ∈ copies t, d = w) :
    tests N M (3*N*a + S) t := by
  intro l x r he
  have ha := ht.bounds a w (by simp [hp])
  have ha' := Int.mul_nonneg (show 0 ≤ 3*N by omega) ha.1
  have hw' := Int.mul_nonneg (show 0 ≤ 3*N by omega) ha.2.2.1
  have hm' := Int.mul_pos hn hm
  rw [jump_eq]
  rw [he, picks_append] at hp
  cases x with
  | pick a' w' =>
    rw [picks] at hp
    rcases List.append_eq_singleton_iff.mp hp with ⟨hl,hr⟩ | ⟨_,hr⟩
    · simp at hr
      simp [threshold, hl, total, hr]
      omega
    · simp at hr
  | copy d =>
    have hd := hc d ((copy_mem d t).mpr ⟨l,r,he⟩)
    rw [picks] at hp
    rcases List.append_eq_singleton_iff.mp hp with ⟨_,hr⟩ | ⟨hl,_⟩
    · have := (ht.order l d r he).2 a w (by simp [hr])
      omega
    · simp [threshold, hl, total, recJump]
      grind only
  | skip =>
    rw [picks] at hp
    rcases List.append_eq_singleton_iff.mp hp with ⟨hl,_⟩ | ⟨hl,_⟩
    · simp [threshold, hl, total]
      omega
    · simp [threshold, hl, total, recJump]
      grind only

/-- At each block we now know a unique selected record, lower bound on
the incoming score and tight interval on selected copies. -/
private def checked (N M : Int) : Int → List Block → Prop
  | b, [] => 0 ≤ b
  | b, t :: ts => ∃ a w, picks t = [(a,w)] ∧ 3*N*a ≤ b ∧
    (∀ d ∈ copies t, w ≤ d ∧ 3*N*d ≤ advance N M b t) ∧
    checked N M (advance N M b t) ts

private theorem check (N M q b : Int) (hn : 0 < N) (hm : 12*q ≤ M) (hq : 0 < q)
    (ts : List Block) (ht : ∀ t ∈ ts, Ordered q t) (hx : run N M b ts)
    (hbs : 2 * boundarySum N M b ts < N*M) :
    checked N M b ts := by
  induction ts generalizing b with
  | nil => exact hx
  | cons t ts ih =>
    have hb := bsum_nonneg N M b (t::ts) hx
    rw [run] at hx
    have he := bsum_nonneg N M _ _ hx.2.2
    rw [boundarySum] at hbs hb
    have ht' := ht t (by simp)
    obtain ⟨a,w,hp⟩ := unique N M q b hn hm hq t ht' hx.1 (by omega) he.1 (by omega)
    have h := tested N M q b hn t ht' (by omega) hx.1 hx.2.1 hp
    exact ⟨a,w,hp,h.1,h.2,ih _ (fun x mem => ht x (List.mem_cons_of_mem _ mem)) hx.2.2 (by omega)⟩


/-- The gap argument for a strictly increasing list of copy slots. -/
private theorem count (G w e : Int) (hg : 0 < G) (he : G*w ≤ e) (ys : List Int)
    (hy : ys.Pairwise (· < ·)) (hi : ∀ d ∈ ys, w ≤ d ∧ G*d ≤ e) :
    G * (ys.length - (1:Int)) ≤ e - G*w := by
  induction ys generalizing w with
  | nil => simp; omega
  | cons d ds ih =>
    obtain ⟨hl,hu⟩ := hi d (by simp)
    have h := Int.mul_le_mul_of_nonneg_left hl (Int.le_of_lt hg)
    cases ds with
    | nil => simp; omega
    | cons x xs =>
      obtain ⟨hx,ht⟩ := List.pairwise_cons.mp hy
      have hh := hi x (by simp)
      have hd : w+1 ≤ x := by have := hx x (by simp); omega
      have h' := Int.mul_le_mul_of_nonneg_left hd (Int.le_of_lt hg)
      rw [Int.mul_add, Int.mul_one] at h'
      have hxx := (List.pairwise_cons.mp ht).1
      have hc := ih x hh.2 ht (by
        intro a ha
        refine ⟨?_,(hi a (List.mem_cons_of_mem _ ha)).2⟩
        rcases List.mem_cons.mp ha with h | h
        · exact Int.le_of_eq h.symm
        · exact Int.le_of_lt (hxx a h))
      simp only [List.length_cons, Int.natCast_add, Int.cast_ofNat_Int, Int.mul_sub,
        Int.mul_add, Int.mul_one] at hc ⊢
      omega

/-- Sum of slacks excluding the initial boundary. -/
private def excess (N M b : Int) (ts : List Block) :=
  boundarySum N M b ts - b - 3*N*total target ts

private theorem excess_cons (N M b : Int) (ts : List Block) {t : Block} {a w : Int}
    (hp : picks t = [(a,w)]) :
    excess N M b (t::ts) = b - 3*N*a + excess N M (advance N M b t) ts := by
  unfold excess
  simp [boundarySum, total, target, hp, advance_eq N M b hp]
  grind only

private theorem excess_lower (N M q b : Int) (hn : 0 < N) (ts : List Block)
    (ht : ∀ t ∈ ts, Ordered q t) (hx : checked N M b ts) :
    0 ≤ excess N M b ts ∧ 3*N*total offset ts ≤ excess N M b ts := by
  induction ts generalizing b with
  | nil => simp [excess, total, boundarySum]
  | cons t ts ih =>
    rw [checked] at hx
    obtain ⟨a,w,hp,ha,hc,hr⟩ := hx
    have := ih _ (fun x mem => ht x (List.mem_cons_of_mem _ mem)) hr
    rw [excess_cons N M b ts hp, total, Int.mul_add]
    have h := count (3*N) w (advance N M b t) (by omega)
      (by rw [advance_eq N M b hp]; omega) _ (ht t (by simp)).increasing hc
    rw [advance_eq N M b hp] at h
    unfold offset at *
    omega

private theorem overlap (G p a b : Int) (hg : 0 < G)
    (h₁ : G*p ≤ b) (h₂ : b - G*p < G) (h₃ : G*a ≤ b) (h₄ : b - G*a < G) :
    a = p := by
  have aux (x y : Int) (hx : G*x ≤ b) (hy : b - G*y < G) : x ≤ y := by
    apply Int.le_of_not_gt
    intro h
    have := Int.mul_le_mul_of_nonneg_left (show y+1 ≤ x by omega) (Int.le_of_lt hg)
    rw [Int.mul_add, Int.mul_one] at this
    omega
  exact Int.le_antisymm (aux a p h₃ h₂) (aux p a h₁ h₄)

private theorem extract (N M q b p : Int) (hn : 0 < N) (ts : List Block)
    (ht : ∀ t ∈ ts, Ordered q t) (hx : checked N M b ts)
    (h₁ : 3*N*p ≤ b) (h₂ : b - 3*N*p < 3*N)
    (hs : excess N M b ts < 3*N) :
    linked p ts := by
  induction ts generalizing b p with
  | nil => exact trivial
  | cons t ts ih =>
    rw [checked] at hx
    obtain ⟨a,w,hp,ha,hc,hr⟩ := hx
    have hts : ∀ u ∈ ts, Ordered q u := fun u hu => ht u (List.mem_cons_of_mem _ hu)
    have he := (excess_lower N M q _ hn ts hts hr).1
    rw [excess_cons N M b ts hp] at hs
    have hap := overlap (3*N) p a b (by omega) h₁ h₂ ha (by omega)
    rw [linked]
    refine ⟨w, by rw [← hap]; exact hp, ?_, ?_⟩
    · intro d hd
      obtain ⟨hwd,hdw⟩ := hc d hd
      rw [advance_eq N M b hp] at hdw
      apply Int.le_antisymm _ hwd
      apply Int.le_of_not_gt
      intro h
      have := Int.mul_le_mul_of_nonneg_left (show w+1 ≤ d by omega) (show 0 ≤ 3*N by omega)
      rw [Int.mul_add, Int.mul_one] at this
      omega
    · apply ih _ _ hts hr
      · rw [advance_eq N M b hp]; omega
      · rw [advance_eq N M b hp]; omega
      · omega


theorem sound (ts : List Block) (N M m q : Int)
    (hn : N = ts.length + (1 : Int)) (hq : 0 < q)
    (hm : M = 6*q*(m+1)) (hsize : total size ts ≤ m) (hm' : 1 ≤ m)
    (ht : ∀ t ∈ ts, Ordered q t) (hx : passes N M ts) : compatible ts := by
  have hn' : 0 < N := by omega
  have nh : 12*q ≤ M := by
    have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ m+1 by omega) (show 0 ≤ 6*q by omega)
    rw [hm]; omega
  have hb := (bsum_nonneg N M (initial M ts) ts hx).1
  have hbs := bsum_bound N M m q ts hn hq hm hsize ht
  have chk := check N M q _ hn' nh hq ts ht hx hbs
  have he := excess_lower N M q _ hn' ts ht chk
  have hi : excess N M (initial M ts) ts + initial M ts = N * (1 + total offset ts) := by
    unfold excess
    rw [boundary_identity M ts N hn]
    omega
  have he' : N * 0 ≤ N * (1 + total offset ts) := by rw [Int.mul_zero]; omega
  have hlo := Int.le_of_mul_le_mul_left he' hn'
  have hu : N * (3 * total offset ts) ≤ N * (1 + total offset ts) := by
    rw [← Int.mul_assoc, Int.mul_comm N 3]
    omega
  have hhi := Int.le_of_mul_le_mul_left hu hn'
  have := Int.mul_le_mul_of_nonneg_left (show 1 + total offset ts ≤ 1 by omega)
    (Int.le_of_lt hn')
  rw [Int.mul_one] at this
  exact ⟨extract N M q _ 0 hn' ts ht chk (by simp [hb]) (by rw [Int.mul_zero]; omega)
    (by omega), by omega, by omega⟩

private theorem fixedSlack (N M b p : Int) (ts : List Block) (h : linked p ts) :
    boundarySum N M b ts = 3*N*(p + total target ts) +
      (ts.length+1 : Int)*(b - 3*N*p) := by
  induction ts generalizing b p with
  | nil => simp [boundarySum, total]; omega
  | cons t ts ih =>
    rw [linked] at h
    obtain ⟨w,hp,_,hr⟩ := h
    rw [boundarySum, ih _ _ hr, advance_eq N M b hp]
    simp [target, hp, total]
    grind only

private theorem run_fixed (N M q S p : Int) (hn : 0 < N) (hm : 0 < M) (hs : 0 ≤ S)
    (ts : List Block) (ht : ∀ t ∈ ts, Ordered q t) (h : linked p ts) (h₀ : 0 ≤ p) :
    run N M (3*N*p + S) ts := by
  induction ts generalizing p with
  | nil =>
    rw [run]
    have := Int.mul_nonneg (show 0 ≤ 3*N by omega) h₀
    omega
  | cons t ts ih =>
    rw [linked] at h
    obtain ⟨w,hp,hc,hr⟩ := h
    have ht' := ht t (by simp)
    have hw := (ht'.bounds p w (by simp [hp])).2.2.1
    have := Int.mul_nonneg (show 0 ≤ 3*N by omega) h₀
    rw [run, advance_eq N M _ hp, show 3*N*p + S - 3*N*p + 3*N*w = 3*N*w + S by omega]
    exact ⟨by omega, pass_of_link N M q S hn hm hs t ht' hp hc,
      ih _ (fun x mem => ht x (List.mem_cons_of_mem _ mem)) hr hw⟩

theorem complete (ts : List Block) (N M q : Int)
    (hn : N = ts.length + (1 : Int)) (hm : 0 < M)
    (ht : ∀ t ∈ ts, Ordered q t) (hc : compatible ts) : passes N M ts := by
  obtain ⟨hl,ho,_⟩ := hc
  have hn' : 0 < N := by omega
  have init : initial M ts = 1 + total offset ts := by
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hn')
    have := fixedSlack N M (initial M ts) 0 ts hl
    rw [boundary_identity M ts N hn, ← hn, Int.zero_add, Int.mul_zero, Int.sub_zero] at this
    omega
  unfold passes
  rw [init, show 1 + total offset ts = 3*N*0 + (1 + total offset ts) by simp]
  exact run_fixed N M q _ 0 hn' hm (by omega) ts ht hl (by omega)

/-- Binary scan at the paper's parameters. The bound m may include extra
positions for alternating rows, the opening boundaries and the closing pair. -/
theorem binary_scan (ts : List Block) (q m : Int) (hq : 0 < q) (hm : 1 ≤ m)
    (hsize : total size ts ≤ m) (ht : ∀ t ∈ ts, Ordered q t) :
    passes (ts.length + (1 : Int)) (6*q*(m+1)) ts ↔ compatible ts :=
  ⟨sound ts _ _ m q rfl hq rfl hsize hm ht,
   complete ts _ _ q rfl (Int.mul_pos (by omega) (by omega)) ht⟩


/-! ## Flat lists of labels

Here each symbol has already been chosen. The two final entries are the
final upper boundary and a lower dummy. -/

structure Label where
  l : Int
  r : Int
  f : Int

def Label.step (x : Label) := x.r - x.l

def label (N i j μ f : Int) : Label :=
  ⟨left N i j μ, right i j μ, f⟩

def entry (N M i : Int) (x : Test) : Label :=
  label N i (jump M x) (average x) (threshold N M x)

def opening (N M i : Int) : Label := label N i (-M) (-1) 0

def flat (N M : Int) : List Block → List Label
  | [] => [⟨0,0,0⟩, ⟨0,0,-(N*M)⟩]
  | t :: ts =>
    let i := N - (ts.length+1 : Int)
    opening N M i :: ((t.map (entry N M i)) ++ flat N M ts)

/-- The score in the paper, before the next test x, partitioning strictly
earlier right labels from the left labels including x. -/
def success (xs : List Label) : Prop :=
  ∀ l x r, xs = l ++ x :: r →
    x.f ≤ 1 + total Label.r l + total Label.l (x :: r)

private def reads : Int → List Label → Prop
  | _, [] => True
  | b, x :: xs => x.f ≤ b ∧ reads (b + x.step) xs

private theorem reads_spec (b : Int) (xs : List Label) :
    reads b xs ↔ ∀ l x r, xs = l ++ x :: r → x.f ≤ b + total Label.step l := by
  induction xs generalizing b with
  | nil => simp [reads]
  | cons y ys ih =>
    rw [reads, ih]
    constructor
    · rintro ⟨h,hh⟩ l x r he
      cases l with
      | nil =>
        simp at he
        simp [← he.1, total, h]
      | cons a l =>
        simp at he
        rw [total, ← he.1, ← Int.add_assoc]
        exact hh l x r he.2
    · intro h
      constructor
      · simpa [total] using h [] y ys rfl
      · intro l x r he
        rw [Int.add_assoc]
        exact h (y::l) x r (by simp [he])

private theorem step_total (xs : List Label) :
    total Label.step xs = total Label.r xs - total Label.l xs := by
  induction xs with
  | nil => simp [total]
  | cons _ _ ih => simp only [total, ih, Label.step]; omega

private theorem success_reads (xs : List Label) :
    success xs ↔ reads (1 + total Label.l xs) xs := by
  rw [reads_spec]
  constructor <;> intro h l x r he <;> have := h l x r he
  · rw [he, total_append, step_total]
    omega
  · rw [he, total_append, step_total] at this
    omega

private theorem reads_append (b : Int) (xs ys : List Label) :
    reads b (xs ++ ys) ↔ reads b xs ∧ reads (b + total Label.step xs) ys := by
  induction xs generalizing b with
  | nil => simp [reads, total]
  | cons _ _ ih => simp [reads, total, ih, Int.add_assoc, and_assoc]

private theorem map_total (N M i : Int) (t : Block) :
    total Label.step (t.map (entry N M i)) = N * total (jump M) t := by
  induction t with
  | nil => simp [total]
  | cons x t ih =>
    simp only [List.map_cons, total, ih, Int.mul_add]
    exact congrArg (· + N * total (jump M) t) (labelEquations N i (jump M x) (average x)).1

private theorem map_tests (N M b i : Int) (t : Block) :
    reads (b - N*M) (t.map (entry N M i)) ↔ tests N M b t := by
  rw [reads_spec]
  constructor
  · intro h l x r he
    have := h (l.map (entry N M i)) (entry N M i x) (r.map (entry N M i))
      (by simp [he])
    rw [map_total] at this
    exact this
  · intro h l x r he
    obtain ⟨u,v,ht,hu,hv⟩ := List.map_eq_append_iff.mp he
    cases v with
    | nil => simp at hv
    | cons y v =>
      simp at hv
      rw [← hu, map_total, ← hv.1]
      exact h u y v ht

private theorem read_flat (N M b : Int) (ts : List Block) (h : 0 ≤ N*M) :
    reads b (flat N M ts) ↔ run N M b ts := by
  induction ts generalizing b with
  | nil =>
    simp [reads, run, flat, Label.step]
    omega
  | cons t ts ih =>
    let i := N - (ts.length + 1 : Int)
    have hstep : b + (opening N M i).step = b - N*M := by
      change b + (right i (-M) (-1) - left N i (-M) (-1)) = _
      rw [(labelEquations ..).1, Int.mul_neg, Int.sub_eq_add_neg]
    have ha : b - N*M + N * total (jump M) t = advance N M b t := by
      unfold advance delta
      grind only
    rw [flat, reads, hstep, reads_append, map_tests, map_total, ha, ih, run]
    rfl

private theorem map_left (N M k : Int) (t : Block) :
    total Label.l (t.map (entry N M (N-k))) =
    total (fun x => left k 0 (jump M x) (average x)) t := by
  induction t with
  | nil => simp [total]
  | cons x t ih => simp [total, ih, entry, label, left]; grind only

private theorem init_flat (N M : Int) (ts : List Block) :
    1 + total Label.l (flat N M ts) = initial M ts := by
  induction ts with
  | nil => simp [total, flat, initial]
  | cons t ts ih =>
    rw [flat, total, total_append, map_left, initial]
    simp only [opening, label, left, Int.sub_zero]
    grind only

/-- The selected symbols pass precisely when the two rows are compatible.
This statement uses left/right sums, without an assumed recurrence. -/
theorem flat_scan (ts : List Block) (q m : Int) (hq : 0 < q) (hm : 1 ≤ m)
    (hsize : total size ts ≤ m) (ht : ∀ t ∈ ts, Ordered q t) :
    success (flat (ts.length + (1 : Int)) (6*q*(m+1)) ts) ↔ compatible ts := by
  rw [success_reads, init_flat, read_flat _ _ _ _ (Int.mul_nonneg (by omega)
    (Int.mul_nonneg (by omega) (by omega)))]
  exact binary_scan ts q m hq hm hsize ht


end Mobile.Scan

namespace Mobile.Scan
open Test

/-! ## Alternating rows

Give every potential slot a pair of positions, even if its bit is zero.
An opening boundary is always followed by a dummy. This doubles the
number of body positions and adds one pair for each boundary.
-/

def pairs : Block → Block
  | [] => []
  | pick a w :: t => pick a w :: skip :: pairs t
  | copy d :: t => skip :: copy d :: pairs t
  | skip :: t => skip :: skip :: pairs t

def pad (t : Block) : Block := skip :: pairs t

/-- Upper positions cannot set copy bits, lower positions cannot set records. -/
inductive Alternates : Block → Prop where
  | nil : Alternates []
  | upper {a w t} : Alternates t → Alternates (pick a w :: skip :: t)
  | lower {d t} : Alternates t → Alternates (skip :: copy d :: t)
  | zero {t} : Alternates t → Alternates (skip :: skip :: t)

/-- The initial skip here stands for the upper opening boundary. -/
theorem pad_rows (t : Block) : Alternates (skip :: pad t) := by
  apply Alternates.zero
  induction t with
  | nil => exact .nil
  | cons x t ih =>
    cases x with
    | pick => exact .upper ih
    | copy => exact .lower ih
    | skip => exact .zero ih

@[simp] theorem picks_pairs (t : Block) : picks (pairs t) = picks t := by
  induction t with
  | nil => rfl
  | cons x _ ih => cases x <;> simp [pairs,picks,ih]

@[simp] theorem copies_pairs (t : Block) : copies (pairs t) = copies t := by
  induction t with
  | nil => rfl
  | cons x _ ih => cases x <;> simp [pairs,copies,ih]

@[simp] theorem picks_pad (t : Block) : picks (pad t) = picks t := by simp [pad,picks]
@[simp] theorem copies_pad (t : Block) : copies (pad t) = copies t := by simp [pad,copies]

private theorem split_pairs (t l : Block) (d : Int) (r : Block)
    (he : pairs t = l ++ copy d :: r) :
    ∃ a b, t = a ++ copy d :: b ∧ picks l = picks a ∧ picks r = picks b := by
  induction t generalizing l with
  | nil => simp [pairs] at he
  | cons x t ih =>
    cases l with
    | nil => cases x <;> simp [pairs] at he
    | cons o l =>
      cases l with
      | nil =>
        cases x <;> simp [pairs] at he
        exact ⟨[],t, by simp [he], by simp [← he.1,picks], by rw [← he.2.2]; simp⟩
      | cons z l =>
        cases x <;> simp [pairs] at he
        · rename_i a w
          obtain ⟨u,v,hh,hl,hr⟩ := ih l he.2.2
          exact ⟨pick a w :: u,v,by simp [hh],by simp [← he.1, ← he.2.1, picks, hl],hr⟩
        · rename_i a
          obtain ⟨u,v,hh,hl,hr⟩ := ih l he.2.2
          exact ⟨copy a :: u,v,by simp [hh],by simp [← he.1, ← he.2.1, picks, hl],hr⟩
        · obtain ⟨u,v,hh,hl,hr⟩ := ih l he.2.2
          exact ⟨skip :: u,v,by simp [hh],by simp [← he.1, ← he.2.1, picks, hl],hr⟩

theorem pad_ordered {q : Int} {t : Block} (h : Ordered q t) : Ordered q (pad t) where
  bounds := by rw [picks_pad]; exact h.bounds
  cb := by rw [copies_pad]; exact h.cb
  increasing := by rw [copies_pad]; exact h.increasing
  order := by
    intro l d r he
    cases l with
    | nil => simp [pad] at he
    | cons x l =>
      simp [pad] at he
      obtain ⟨u,v,hh,hl,hr⟩ := split_pairs t l d r he.2
      rw [← he.1,picks,hl,hr]
      exact h.order u d v hh


def positions (ts : List Block) : Int := 2 * (total size ts + ts.length + 1)

private theorem pairs_size (t : Block) : size (pairs t) = 2 * size t := by
  unfold size
  induction t with
  | nil => simp [pairs]
  | cons x _ ih => cases x <;> simp [pairs] <;> omega

private theorem padded_size (ts : List Block) :
    total size (ts.map pad) = 2 * total size ts + ts.length := by
  induction ts with
  | nil => simp [total]
  | cons t ts ih =>
    have : size (pad t) = 2 * size t + 1 := by rw [← pairs_size]; simp [size,pad]
    simp [total, ih, this]; omega

/-- Twice the number of unpadded slots and boundaries, independently of
the symbols chosen at those slots. -/
theorem flat_length (N M : Int) (ts : List Block) :
    (flat N M (ts.map pad)).length = positions ts := by
  induction ts with
  | nil => simp [flat, positions, total]
  | cons t ts ih =>
    have : size (pad t) = 2 * size t + 1 := by rw [← pairs_size]; simp [size,pad]
    unfold size at this
    unfold positions at *
    simp [flat,total]; unfold size at *; omega

theorem position_bounds (ts : List Block) :
    1 ≤ positions ts ∧ total size (ts.map pad) ≤ positions ts := by
  have hn : 0 ≤ total size ts := by
    induction ts with
    | nil => simp [total]
    | cons t ts ih => rw [total]; unfold size at *; omega
  rw [padded_size]
  unfold positions
  omega

end Mobile.Scan
