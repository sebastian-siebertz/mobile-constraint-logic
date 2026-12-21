module
public import Std

@[expose] public section
/-!
# Free space on induced paths

The path is a list of distinct vertices, a placement on it is a bit per
vertex. We first prove the packing algorithm on bits. We then show how
to implement each move in an arbitrary graph with a fixed exterior.
-/
namespace Mobile.Path

abbrev Bits := List Bool

def Valid : Bits → Prop
  | [] => True
  | false :: bs => Valid bs
  | true :: bs => bs.head? ≠ some true ∧ Valid bs

inductive Shift : Bits → Bits → Prop
  | left (bs) : Shift (false :: true :: bs) (true :: false :: bs)
  | right (bs) : Shift (true :: false :: bs) (false :: true :: bs)
  | cons {s t} (b) : Shift s t → Shift (b :: s) (b :: t)

/-- Every state along the way is independent. -/
inductive Steps : Bits → Bits → Prop
  | refl {s} : Valid s → Steps s s
  | snoc {s t r} : Steps s t → Shift t r → Valid r → Steps s r

variable {s t r : Bits}

theorem Shift.length (m : Shift s t) : s.length = t.length := by
  induction m <;> simp_all

theorem Shift.rev (m : Shift s t) : Shift t s := by
  induction m with
  | left => exact .right _
  | right => exact .left _
  | cons _ _ ih => exact .cons _ ih

theorem Steps.valid (m : Steps s t) : Valid t := by
  cases m <;> assumption

theorem Steps.trans (st : Steps s t) (tr : Steps t r) : Steps s r := by
  induction tr with
  | refl => exact st
  | snoc _ m h ih => exact .snoc ih m h

theorem Steps.rev (st : Steps s t) : Steps t s := by
  induction st with
  | refl h => exact .refl h
  | snoc w m h ih => exact (Steps.snoc (.refl h) m.rev w.valid).trans ih

theorem Steps.pad (st : Steps s t) : Steps (false :: s) (false :: t) := by
  induction st with
  | refl h => exact .refl h
  | snoc _ m h ih => exact .snoc ih (.cons _ m) h

theorem Steps.freeze (st : Steps s t) :
    Steps (true :: false :: s) (true :: false :: t) := by
  induction st with
  | refl h => exact .refl ⟨by simp,h⟩
  | snoc _ m h ih => exact .snoc ih (.cons _ (.cons _ m)) ⟨by simp,h⟩

/-- Left packed placements. -/
inductive Packed : Bits → Prop
  | empty (n : Nat) : Packed (List.replicate n false)
  | last : Packed [true]
  | pair {s : Bits} : Packed s → Packed (true :: false :: s)

theorem noTokens (n : Nat) : (List.replicate n false).count true = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem Packed.unique (hs : Packed s) (ht : Packed t)
    (hl : s.length = t.length) (hc : s.count true = t.count true) : s = t := by
  induction hs generalizing t with
  | empty n =>
    cases ht with
    | empty => simp at hl; rw [hl]
    | last | pair => simp [noTokens] at hc
  | last =>
    cases ht with
    | empty => simp [noTokens] at hc
    | last => rfl
    | pair => simp at hl
  | pair _ ih =>
    cases ht with
    | empty => simp [noTokens] at hc
    | last => simp at hl
    | pair hp =>
      simp at hl hc
      rw [ih hp hl hc]

/-- Normalize the tail first. If it is nonempty, its first token can
fill the vacant first site. Freeze this token and normalize again. -/
theorem pack (s : Bits) (hs : Valid s) :
    ∃ t, Steps s t ∧ Packed t ∧ s.length = t.length ∧ s.count true = t.count true := by
  match s with
  | [] => exact ⟨_, .refl hs, .empty 0, rfl, rfl⟩
  | [true] => exact ⟨_, .refl hs, .last, rfl, rfl⟩
  | true :: true :: _ => simp [Valid] at hs
  | true :: false :: bs =>
    obtain ⟨t,m,hp,hl,hc⟩ := pack bs hs.2
    exact ⟨_,m.freeze,.pair hp,by simp [hl],by simp [hc]⟩
  | false :: bs =>
    obtain ⟨t,m,hp,hl,hc⟩ := pack bs hs
    cases hp with
    | empty n =>
      refine ⟨_,m.pad,?_,by simp [hl],by simp [hc]⟩
      simpa [List.replicate_succ] using Packed.empty (n+1)
    | last =>
      exact ⟨_,m.pad.snoc (.left []) (by simp [Valid]),.pair (.empty 0),by simp [hl],by simp [hc]⟩
    | @pair u _ =>
      have shifted := m.pad.snoc (.left (false :: u)) ⟨by simp,m.valid.2⟩
      obtain ⟨t,n,hp',hl',hc'⟩ := pack (false :: u) m.valid.2
      refine ⟨_,shifted.trans n.freeze,.pair hp',?_,?_⟩
      · simp at hl hl' ⊢; omega
      · simp at hc hc' ⊢; omega
termination_by s.length
decreasing_by all_goals simp_all <;> omega

theorem rearrange (hs : Valid s) (ht : Valid t) (hl : s.length = t.length)
    (hc : s.count true = t.count true) : Steps s t := by
  obtain ⟨u,m,hp,hu,cu⟩ := pack s hs
  obtain ⟨v,n,hp',hv,cv⟩ := pack t ht
  have eq := hp.unique hp' (by omega) (by omega)
  subst v
  exact m.trans n.rev

section Graph

variable {V : Type} {adj : V → V → Prop} {vs ext : List V}

def Apart (adj : V → V → Prop) (x y : V) := x ≠ y ∧ ¬adj x y ∧ ¬adj y x

abbrev Independent (adj : V → V → Prop) (xs : List V) := xs.Pairwise (Apart adj)

/-- Adjacency is assumed in both directions along each path edge.
The representation also works for graphs with directed exterior edges. -/
inductive Induced (adj : V → V → Prop) : List V → Prop
  | nil : Induced adj []
  | one (x : V) : Induced adj [x]
  | cons {x y : V} {xs : List V} : x ≠ y → adj x y → adj y x →
      (∀ z ∈ xs, Apart adj x z) → Induced adj (y :: xs) → Induced adj (x :: y :: xs)

def tokens : List V → Bits → List V
  | x :: xs, true :: bs => x :: tokens xs bs
  | _ :: xs, false :: bs => tokens xs bs
  | _, _ => []

theorem tokens_count (hl : vs.length = s.length) : (tokens vs s).length = s.count true := by
  induction vs generalizing s with
  | nil => cases s <;> simp_all [tokens]
  | cons x xs ih =>
    cases s with
    | nil => simp at hl
    | cons b bs =>
      simp at hl
      cases b <;> simp [tokens, ih hl]

theorem tokens_sub (vs : List V) (s : Bits) : tokens vs s ⊆ vs := by
  induction vs generalizing s with
  | nil => simp [tokens]
  | cons x xs ih =>
    cases s with
    | nil => simp [tokens]
    | cons b bs =>
      cases b
      · exact List.Subset.trans (ih bs) (List.subset_cons_of_subset _ (List.Subset.refl _))
      · exact List.cons_subset_cons _ (ih bs)

theorem Induced.independent (path : Induced adj vs) (hs : Valid s) :
    Independent adj (tokens vs s) := by
  induction path generalizing s with
  | nil => simp [tokens,Independent]
  | one x =>
    cases s with
    | nil => simp [tokens,Independent]
    | cons b bs => cases b <;> simp [tokens,Independent]
  | @cons x y xs _ _ _ apart _ ih =>
    cases s with
    | nil => simp [tokens,Independent]
    | cons b bs =>
      cases b with
      | false => exact ih hs
      | true =>
        refine List.pairwise_cons.mpr ⟨?_,ih hs.2⟩
        cases bs with
        | nil => simp [tokens]
        | cons d ds =>
          cases d
          · exact fun z hz => apart z (tokens_sub xs ds hz)
          · simp [Valid] at hs

theorem Induced.valid (path : Induced adj vs) (hl : vs.length = s.length)
    (hs : Independent adj (tokens vs s)) : Valid s := by
  induction path generalizing s with
  | nil => cases s <;> simp_all [Valid]
  | one x =>
    match s with
    | [] => simp at hl
    | [b] => cases b <;> simp [Valid]
    | _ :: _ :: _ => simp at hl
  | @cons x y xs _ edge _ _ _ ih =>
    cases s with
    | nil => simp at hl
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      cases b with
      | false => exact ih (s := bs) hl hs
      | true =>
        have pair := List.pairwise_cons.mp (show Independent adj (x :: tokens (y :: xs) bs) from hs)
        refine ⟨?_,ih hl pair.2⟩
        match bs with
        | [] => simp
        | false :: _ => simp
        | true :: _ => exact False.elim ((pair.1 y (by simp [tokens])).2.1 edge)

/-- A single token travels one edge. The list prefix and suffix are fixed. -/
inductive Swap (adj : V → V → Prop) (vs : List V) : List V → List V → Prop
  | first {x y : V} {xs : List V} : x ∈ vs → y ∈ vs → adj x y → Swap adj vs (x::xs) (y::xs)
  | cons {x : V} {xs ys : List V} : Swap adj vs xs ys → Swap adj vs (x::xs) (x::ys)

theorem Swap.widen {ws xs ys : List V} (m : Swap adj vs xs ys) (h : vs ⊆ ws) :
    Swap adj ws xs ys := by
  induction m with
  | first hx hy e => exact .first (h hx) (h hy) e
  | cons _ ih => exact .cons ih

theorem Induced.tail {x : V} (p : Induced adj (x :: vs)) : Induced adj vs := by
  cases p with
  | one => exact .nil
  | cons _ _ _ _ q => exact q

theorem Shift.swap (path : Induced adj vs) (hl : vs.length = s.length)
    (m : Shift s t) (ext : List V) :
    Swap adj vs (tokens vs s ++ ext) (tokens vs t ++ ext) := by
  induction m generalizing vs with
  | left =>
    cases path with
    | nil | one => simp at hl
    | cons _ _ e _ _ => exact .first (by simp) (by simp) e
  | right =>
    cases path with
    | nil | one => simp at hl
    | cons _ e _ _ _ => exact .first (by simp) (by simp) e
  | cons b _ ih =>
    cases vs with
    | nil => simp at hl
    | cons x xs =>
      simp at hl
      have m := (ih path.tail hl).widen (List.subset_cons_of_subset x (List.Subset.refl xs))
      cases b
      · exact m
      · exact .cons m


/-- Each state records the occupied vertices of the path. Independence is
checked after appending the *same* exterior at every step. -/
inductive Slides (adj : V → V → Prop) (vs ext : List V) : List V → List V → Prop
  | start {xs : List V} : Independent adj (xs ++ ext) → Slides adj vs ext xs xs
  | step {xs ys zs : List V} : Slides adj vs ext xs ys →
      Swap adj vs (ys ++ ext) (zs ++ ext) →
      Independent adj (zs ++ ext) → Slides adj vs ext xs zs

theorem Steps.realize (path : Induced adj vs) (hl : vs.length = s.length)
    (ex : Independent adj ext) (free : ∀ x ∈ vs, ∀ y ∈ ext, Apart adj x y) (m : Steps s t) :
    Slides adj vs ext (tokens vs s) (tokens vs t) := by
  have legal {b : Bits} (h : Valid b) : Independent adj (tokens vs b ++ ext) :=
    List.pairwise_append.mpr ⟨path.independent h,ex,
      fun x hx => free x (tokens_sub vs b hx)⟩
  have len {b : Bits} (w : Steps s b) : vs.length = b.length := by
    induction w with
    | refl => exact hl
    | snoc _ step _ ih => exact ih.trans step.length
  induction m with
  | refl h => exact .start (legal h)
  | snoc w m h ih => exact .step ih (m.swap path (len w) ext) (legal h)

/-- The path lemma, including an arbitrary disjoint non-interfering exterior. -/
theorem induced_path (path : Induced adj vs) (ls : vs.length = s.length)
    (lt : vs.length = t.length)
    (hs : Independent adj (tokens vs s ++ ext)) (ht : Independent adj (tokens vs t ++ ext))
    (free : ∀ x ∈ vs, ∀ y ∈ ext, Apart adj x y)
    (same : (tokens vs s).length = (tokens vs t).length) :
    Slides adj vs ext (tokens vs s) (tokens vs t) := by
  obtain ⟨src,ex,_⟩ := List.pairwise_append.mp hs
  have dst := (List.pairwise_append.mp ht).1
  rw [tokens_count ls,tokens_count lt] at same
  exact (rearrange (path.valid ls src) (path.valid lt dst) (ls.symm.trans lt) same).realize
    path ls ex free

end Graph
end Mobile.Path

namespace Mobile.Path

/-- A private path starting at the port. The first 2d sites are empty. -/
def pairs : Nat → Bits
  | 0 => []
  | n+1 => false :: true :: pairs n

def standard (P d : Nat) : Bits := List.replicate (2*d) false ++ pairs (P-d)

theorem pairs_spec (n : Nat) :
    (pairs n).length = 2*n ∧ (pairs n).count true = n ∧
    Valid (pairs n) ∧ (pairs n).head? ≠ some true := by
  induction n with
  | zero => simp [pairs,Valid]
  | succ n ih => simp [pairs,Valid,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2]; omega

theorem standard_spec (P d : Nat) (hd : d ≤ P) :
    (standard P d).length = 2*P ∧ (standard P d).count true = P-d ∧
    Valid (standard P d) ∧ (standard P d).head? ≠ some true := by
  have hp := pairs_spec (P-d)
  have aux (n : Nat) : Valid (List.replicate n false ++ pairs (P-d)) ∧
      (List.replicate n false ++ pairs (P-d)).head? ≠ some true := by
    induction n with
    | zero => exact hp.2.2
    | succ n ih => simp [List.replicate_succ,Valid,ih.1]
  refine ⟨?_,?_,aux _⟩
  · simp [standard,hp.1]; omega
  · simp [standard,hp.2.1,noTokens]

theorem join_valid {s : Bits} (hs : Valid s) (endFree : s.head? ≠ some true)
    (P d : Nat) : Valid ((standard P d).reverse ++ s) := by
  have pad (i : Nat) : Valid (List.replicate i false ++ s) ∧
      (List.replicate i false ++ s).head? ≠ some true := by
    induction i with
    | zero => exact ⟨hs,endFree⟩
    | succ i ih => simp [List.replicate_succ,Valid,ih.1]
  have pre (n : Nat) (b : Bits) (hb : Valid b) : Valid ((pairs n).reverse ++ b) := by
    induction n generalizing b with
    | zero => exact hb
    | succ n ih =>
      simp only [pairs,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
      exact ih _ ⟨by simp,hb⟩
  simp only [standard,List.reverse_append,List.reverse_replicate,List.append_assoc]
  exact pre _ _ (pad _).1

def joined (P d e : Nat) := (standard P d).reverse ++ standard P e

theorem joined_spec {P d e : Nat} (hd : d ≤ P) (he : e ≤ P) :
    (joined P d e).length = 4*P ∧ (joined P d e).count true = (P-d)+(P-e) ∧
    Valid (joined P d e) := by
  obtain ⟨ld,cd,_,_⟩ := standard_spec P d hd
  obtain ⟨le,ce,hv,hf⟩ := standard_spec P e he
  refine ⟨?_,?_,join_valid hv hf _ _⟩
  · simp [joined,ld,le]; omega
  · simp [joined,cd,ce]

/-- Every feasible redistribution of deficit along two joined private paths
can be implemented by slides, leaving all exterior tokens fixed. -/
theorem transfer {V : Type} {adj : V → V → Prop} {vs ext : List V} {P d e d' e' : Nat}
    (path : Induced adj vs) (hl : vs.length = 4*P)
    (ex : Independent adj ext) (free : ∀ x ∈ vs, ∀ y ∈ ext, Apart adj x y)
    (hd : d ≤ P) (he : e ≤ P) (hd' : d' ≤ P) (he' : e' ≤ P) (bal : d+e = d'+e') :
    Slides adj vs ext (tokens vs (joined P d e)) (tokens vs (joined P d' e')) := by
  obtain ⟨ls,cs,hs⟩ := joined_spec hd he
  obtain ⟨lt,ct,ht⟩ := joined_spec hd' he'
  exact (rearrange hs ht (ls.trans lt.symm) (by omega)).realize path (hl.trans ls.symm) ex free

end Mobile.Path
