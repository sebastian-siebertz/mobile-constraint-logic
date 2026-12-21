module
public import Mobile.Scan
public import Mathlib.Logic.Relation

@[expose] public section
/-!
# Changing a letter by copying a word (§3.1)

Upper and lower rows are lists of blocks. Each block lists the selected
slots only, so empty lists denote an erasure. Arbitrary malformed rows are
allowed during rewriting. The relation 'Cross' tests the two rows together.
-/

namespace Mobile.Words

open Relation

abbrev Word := List Int
abbrev Upper := List (List (Int × Int))
abbrev Lower := List (List Int)
abbrev Digraph := Int → Int → Prop

def Valid (q : Int) (H : Digraph) : Option Int → Word → Prop
  | _, [] => True
  | p, a::w => 0 ≤ a ∧ a < q ∧ (∀ b, p = some b → H b a) ∧ Valid q H (some a) w

def encode : Int → Word → Upper
  | _, [] => []
  | p, a::w => [(p,a)] :: encode a w

theorem injective (p : Int) (u v : Word) (h : encode p u = encode p v) : u = v := by
  induction u generalizing p v with
  | nil => cases v <;> simp_all [encode]
  | cons a u ih =>
    cases v with
    | nil => simp [encode] at h
    | cons b v =>
      simp [encode] at h
      rw [h.1] at *
      exact congrArg (b :: ·) (ih _ _ h.2)

def full (w : Word) : Lower := w.map (fun d => [d])

def PartialCopy : Word → Lower → Prop
  | [], [] => True
  | d :: w, t :: ts => (t = [d] ∧ PartialCopy w ts) ∨ (t = [] ∧ ts = full w)
  | _, _ => False

/-- At most one substitution. Equal words are allowed as a null step. -/
def Near : Word → Word → Prop
  | [], [] => True
  | a :: u, b :: v => (a = b ∧ Near u v) ∨ u = v
  | _, _ => False

private theorem full_injective (u v : Word) (h : full u = full v) : u = v := by
  have hh : ∀ w : Word, (full w).flatten = w := by
    intro w
    induction w with
    | nil => rfl
    | cons d w ih => simp [full] at *; exact ih
  exact (hh u).symm.trans ((congrArg List.flatten h).trans (hh v))

theorem common_copy (u v : Word) :
    Near u v ↔ ∃ y, PartialCopy u y ∧ PartialCopy v y := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact ⟨fun _ => ⟨[], trivial, trivial⟩, fun _ => trivial⟩
    | cons =>
      constructor
      · intro h; cases h
      · rintro ⟨y,h,k⟩
        cases y <;> simp [PartialCopy] at *
  | cons a u ih =>
    cases v with
    | nil =>
      constructor
      · intro h; cases h
      · rintro ⟨y,h,k⟩
        cases y <;> simp [PartialCopy] at *
    | cons b v =>
      rw [Near]
      constructor
      · rintro (⟨rfl,h⟩|rfl)
        · obtain ⟨y,h₁,h₂⟩ := (ih v).mp h
          exact ⟨[a] :: y, Or.inl ⟨rfl,h₁⟩, Or.inl ⟨rfl,h₂⟩⟩
        · exact ⟨[] :: full u, Or.inr ⟨rfl,rfl⟩, Or.inr ⟨rfl,rfl⟩⟩
      · rintro ⟨y,h,k⟩
        cases y with
        | nil => cases h
        | cons d y =>
          rw [PartialCopy] at h k
          rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> rcases k with ⟨e,k⟩ | ⟨e,k⟩
          · exact Or.inl ⟨by simpa using e,(ih v).mpr ⟨y,h,k⟩⟩
          · cases e
          · cases e
          · exact Or.inr (full_injective _ _ (h.symm.trans k))

variable (q : Int) (H : Digraph)

def Cross (u : Upper) (y : Lower) : Prop :=
  ∃ w, Valid q H none w ∧ u = encode 0 w ∧ PartialCopy w y

inductive Page where
  | left (upper : Upper) (lower : Lower)
  | right (upper : Upper) (lower : Lower)

open Page

inductive RowMove : Page → Page → Prop where
  | lower {u y z} : RowMove (left u y) (left u z)
  | upper {u v y} : RowMove (right u y) (right v y)
  | across {u y} : Cross q H u y → RowMove (left u y) (right u y)
  | back {u y} : Cross q H u y → RowMove (right u y) (left u y)

def Change (u v : Word) := Valid q H none u ∧ Valid q H none v ∧ Near u v

def start (w : Word) := left (encode 0 w) (List.replicate w.length [])

theorem simulate {u v : Word} (h : Change q H u v) :
    ReflTransGen (RowMove q H) (start u) (start v) := by
  obtain ⟨vu,vv,hd⟩ := h
  obtain ⟨y,hu,hv⟩ := (common_copy u v).mp hd
  have h₁ : Cross q H (encode 0 u) y := ⟨u,vu,rfl,hu⟩
  have h₂ : Cross q H (encode 0 v) y := ⟨v,vv,rfl,hv⟩
  exact .tail (.tail (.tail (.tail (.single .lower) (.across h₁)) .upper) (.back h₂)) .lower

private def invariant (w : Word) : Page → Prop
  | left u _ => ∃ a, ReflTransGen (Change q H) w a ∧ u = encode 0 a
  | right _ y => ∃ a, ReflTransGen (Change q H) w a ∧ Valid q H none a ∧ PartialCopy a y

private theorem step {w : Word} {s t : Page} (h : invariant q H w s)
    (e : RowMove q H s t) : invariant q H w t := by
  cases e with
  | lower => exact h
  | upper => exact h
  | across hc =>
    obtain ⟨a,hr,ha⟩ := h
    obtain ⟨b,hb,he,hp⟩ := hc
    exact ⟨b, injective 0 a b (ha.symm.trans he) ▸ hr, hb, hp⟩
  | back hc =>
    obtain ⟨a,hr,ha,hy⟩ := h
    obtain ⟨b,hb,he,hp⟩ := hc
    exact ⟨b,.tail hr ⟨ha,hb,(common_copy a b).mpr ⟨_,hy,hp⟩⟩,he⟩

theorem word_iff_rows (u v : Word) :
    ReflTransGen (Change q H) u v ↔ ReflTransGen (RowMove q H) (start u) (start v) := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact ih.trans (simulate q H e)
  · intro h
    have aux : ∀ t, ReflTransGen (RowMove q H) (start u) t → invariant q H u t := by
      intro t ht
      induction ht with
      | refl => exact ⟨u,.refl,rfl⟩
      | tail _ e ih => exact step q H ih e
    obtain ⟨a,hr,he⟩ := aux _ h
    exact injective 0 a v he.symm ▸ hr


/-! ## Identifying 'Cross' with a successful test sequence

The layout assumption 'Allowed' restricts each selected record to an
available position in that block. It does not impose agreement of the
selected records or require any particular number of selected positions.
-/

open Mobile.Scan

def Allowed : Option Int → List Block → Prop
  | _, [] => True
  | p, t :: ts =>
    (∀ a w, (a,w) ∈ picks t → match p with
      | none => a = 0
      | some _ => H a w) ∧ Allowed (some 0) ts

private theorem to_word (p : Option Int) (ts : List Block)
    (ht : ∀ t ∈ ts, Ordered q t) (ha : Allowed H p ts)
    (hl : linked (p.getD 0) ts) :
    ∃ w, Valid q H p w ∧ ts.map picks = encode (p.getD 0) w := by
  induction ts generalizing p with
  | nil => exact ⟨[],trivial,rfl⟩
  | cons t ts ih =>
    rw [linked] at hl
    rw [Allowed] at ha
    obtain ⟨w,hp,_,hr⟩ := hl
    have hmem : (p.getD 0,w) ∈ picks t := by simp [hp]
    have hb := (ht t (by simp)).bounds _ _ hmem
    have hh := ha.1 _ _ hmem
    have ha' : Allowed H (some w) ts := by
      cases ts with
      | nil => trivial
      | cons => exact ha.2
    obtain ⟨u,vu,he⟩ := ih (some w) (fun x hx => ht x (List.mem_cons_of_mem _ hx)) ha' hr
    refine ⟨w :: u, ?_, ?_⟩
    · rw [Valid]
      refine ⟨hb.2.2.1,hb.2.2.2,?_,vu⟩
      intro b h
      subst p
      exact hh
    · simp [encode, hp, he]

private theorem slots {t : Block} (h : Ordered q t)
    {w : Int} (hc : ∀ d ∈ copies t, d = w) :
    copies t = [] ∨ copies t = [w] := by
  have hh := h.increasing
  cases he : copies t with
  | nil => exact .inl rfl
  | cons d ds =>
    rw [he] at hc hh
    have hd := hc d (by simp)
    cases ds with
    | nil => exact .inr (by rw [hd])
    | cons e es =>
      have := hc e (by simp)
      have := (List.pairwise_cons.mp hh).1 e (by simp)
      omega

private theorem copies_upper (ts : List Block) (p : Int)
    (ht : ∀ t ∈ ts, Ordered q t) (hl : linked p ts) :
    total offset ts ≤ 0 := by
  induction ts generalizing p with
  | nil => simp [total]
  | cons t ts ih =>
    rw [linked] at hl
    obtain ⟨w,_,hc,hr⟩ := hl
    have := ih w (fun x hx => ht x (List.mem_cons_of_mem _ hx)) hr
    rw [total]
    rcases slots q (ht t (by simp)) hc with h|h <;> simp [offset, h] at * <;> omega

private theorem to_partial (ts : List Block) (p : Int) (u : Word)
    (ht : ∀ t ∈ ts, Ordered q t) (hl : linked p ts) (he : ts.map picks = encode p u)
    (ho : -1 ≤ total offset ts) :
    PartialCopy u (ts.map copies) ∧ (0 ≤ total offset ts → ts.map copies = full u) := by
  induction ts generalizing p u with
  | nil => cases u <;> simp [encode, full, PartialCopy] at *
  | cons t ts ih =>
    rw [linked] at hl
    obtain ⟨w,hp,hc,hr⟩ := hl
    cases u with
    | nil => simp [encode] at he
    | cons a u =>
      simp [hp, encode] at he
      obtain ⟨rfl,he⟩ := he
      have hts : ∀ x ∈ ts, Ordered q x := fun x hx => ht x (List.mem_cons_of_mem _ hx)
      have hn := copies_upper q ts w hts hr
      rw [total] at ho ⊢
      rcases slots q (ht t (by simp)) hc with h|h
      · have : offset t = -1 := by simp [offset,h]
        have hi := ih w u hts hr he (by omega)
        refine ⟨Or.inr ⟨h,hi.2 (by omega)⟩, ?_⟩
        intro
        omega
      · have : offset t = 0 := by simp [offset,h]
        have hi := ih w u hts hr he (by omega)
        refine ⟨Or.inl ⟨h,hi.1⟩, ?_⟩
        intro hh
        have hfull := hi.2 (by omega)
        simp [h,hfull,full]

private theorem full_link (ts : List Block) (p : Int) (u : Word)
    (he : ts.map picks = encode p u) (hf : ts.map copies = full u) :
    linked p ts ∧ total offset ts = 0 := by
  induction ts generalizing p u with
  | nil => simp [linked, total]
  | cons t ts ih =>
    cases u with
    | nil => simp [encode] at he
    | cons a u =>
      simp [encode] at he
      change copies t :: ts.map copies = [a] :: full u at hf
      rw [List.cons.injEq] at hf
      obtain ⟨hl,ho⟩ := ih a u he.2 hf.2
      rw [linked, total]
      exact ⟨⟨a,he.1,by simp [hf.1],hl⟩, by simp [offset, hf.1, ho]⟩

private theorem from_partial (ts : List Block) (p : Int) (u : Word)
    (he : ts.map picks = encode p u) (hc : PartialCopy u (ts.map copies)) :
    linked p ts ∧ -1 ≤ total offset ts ∧ total offset ts ≤ 0 := by
  induction ts generalizing p u with
  | nil => simp [linked, total]
  | cons t ts ih =>
    cases u with
    | nil => simp [encode] at he
    | cons a u =>
      simp [encode] at he
      rw [List.map_cons, PartialCopy] at hc
      rw [linked, total]
      rcases hc with ⟨hc,hr⟩|⟨hc,hr⟩
      · obtain ⟨hl,ho⟩ := ih a u he.2 hr
        have h : offset t = 0 := by simp [offset,hc]
        exact ⟨⟨a,he.1,by simp [hc],hl⟩, by simpa [h] using ho⟩
      · obtain ⟨hl,ho⟩ := full_link ts a u he.2 hr
        exact ⟨⟨a,he.1,by simp [hc],hl⟩, by simp [ho,offset,hc]⟩

theorem cross_iff_flat (ts : List Block) (m : Int) (hq : 0 < q) (hm : 1 ≤ m)
    (hsize : total size ts ≤ m) (ht : ∀ t ∈ ts, Ordered q t) (ha : Allowed H none ts) :
    Cross q H (ts.map picks) (ts.map copies) ↔
      success (flat (ts.length + (1:Int)) (6*q*(m+1)) ts) := by
  rw [flat_scan ts q m hq hm hsize ht]
  constructor
  · rintro ⟨w,_,he,hp⟩
    exact from_partial ts 0 w he hp
  · rintro ⟨hl,ho,_⟩
    obtain ⟨w,vw,he⟩ := to_word q H none ts ht ha hl
    exact ⟨w,vw,he,(to_partial q ts 0 w ht hl he ho).1⟩

end Mobile.Words


namespace Mobile.Words
open Mobile.Scan

private theorem pad_allowed (H : Digraph) (p : Option Int) (ts : List Block)
    (ha : Allowed H p ts) : Allowed H p (ts.map pad) := by
  induction ts generalizing p with
  | nil => trivial
  | cons t ts ih =>
    rw [Allowed] at ha
    rw [List.map_cons, Allowed, picks_pad]
    exact ⟨ha.1, ih _ ha.2⟩

/-- After alternating rows and using the actual length for m. -/
theorem cross_iff_padded (q : Int) (H : Digraph) (ts : List Block)
    (hq : 0 < q) (ht : ∀ t ∈ ts, Ordered q t) (ha : Allowed H none ts) :
    Cross q H (ts.map picks) (ts.map copies) ↔
      success (flat (ts.length + (1:Int)) (6*q*(positions ts + 1)) (ts.map pad)) := by
  have hp : ∀ t ∈ ts.map pad, Ordered q t := by
    intro t h
    obtain ⟨t,ht',rfl⟩ := List.mem_map.mp h
    exact pad_ordered (ht t ht')
  have := cross_iff_flat q H (ts.map pad) (positions ts) hq
    (position_bounds ts).1 (position_bounds ts).2 hp (pad_allowed H none ts ha)
  simpa [List.map_map,Function.comp_def] using this

end Mobile.Words
