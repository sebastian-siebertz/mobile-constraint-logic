module
public import Mobile.Spine

@[expose] public section
noncomputable section
namespace Mobile.Board.Build
variable {W E : Type}
open Interlock Sum
variable {G : Board W E} (s : Spine G) {A P : ℕ} {hp : 0 < P}

def markAt (n i : ℤ) : Point := toLex (n,i)

theorem compare {n i m j} :
    markAt n i < markAt m j ↔ n < m ∨ n = m ∧ i < j := Prod.Lex.toLex_lt_toLex

theorem compareLe {n i m j} :
    markAt n i ≤ markAt m j ↔ n < m ∨ n = m ∧ i ≤ j := Prod.Lex.toLex_le_toLex

@[simp] theorem mark_eq {n i m j} :
    markAt n i = markAt m j ↔ n = m ∧ i = j := by simp [markAt]

def indexAt (G : Board W E) (A : ℕ) (e : E) := pos (CapL G A e) (CapR G A e)
def asc (e : E) := s.rank (G.port e false) < s.rank (G.port e true)
instance (e : E) : Decidable (asc s e) := by unfold asc; infer_instance

def mid (A P : ℕ) (e : E) (p : V) : Point :=
  let i := indexAt G A e p
  let j := if asc s e then i else indexAt G A e V.y - i
  markAt (G.gapIndex s.rank e) (2*(P:ℤ)+j)

def coord : Node G A P → Point
  | inl (x,i) => markAt (s.rank x) i.val
  | inr ⟨e,p⟩ => mid s A P e p.val

theorem less_y {e : E} (p : Core G A e) :
    indexAt G A e p.val < indexAt G A e V.y := by
  have a := pos_bound p.property.1
  have b := p.property.2
  unfold indexAt
  have := (port_edge (CapL G A e) (CapR G A e)).2.2
  have n : pos (CapL G A e) (CapR G A e) p.val ≠ pos (CapL G A e) (CapR G A e) V.y := by
    intro eq
    rw [pos_unique (q := V.y) p.property.1 trivial eq] at b
    simp [interior] at b
  omega

theorem unique_coord : Function.Injective (coord s (A := A) (P := P)) := by
  rintro (⟨x,i⟩|⟨f,p⟩) (⟨y,j⟩|⟨g,q⟩) h <;> simp only [coord,mid,mark_eq] at h
  · rw [s.inj h.1,Fin.ext (by omega : i.val = j.val)]
  · omega
  · omega
  · obtain rfl : f = g := s.distinct h.1
    have := less_y p
    have := less_y q
    have eq : indexAt G A f p.val = indexAt G A f q.val := by split at h <;> omega
    rw [show p = q from Subtype.ext (pos_unique p.property.1 q.property.1 eq)]

theorem above_zero {e : E} (p : Core G A e) : 0 < indexAt G A e p.val := by
  by_contra! h
  have eq : pos (CapL G A e) (CapR G A e) p.val = pos (CapL G A e) (CapR G A e) V.x :=
    Nat.eq_zero_of_le_zero h
  have b := p.property.2
  rw [pos_unique (q := V.x) p.property.1 trivial eq] at b
  simp [interior] at b

variable {e f : E} {p q r t : V}

theorem between (hp : 0 < P) (ip : InLock G A e p) :
    markAt (G.gapIndex s.rank e) 0 ≤ coord s (embed G A P hp e p) ∧
    coord s (embed G A P hp e p) ≤ markAt (G.gapIndex s.rank e+1) 0 := by
  have := s.unit e
  rcases interior_or_side ip with c|⟨b,rfl⟩
  · rw [show embed G A P hp e p = _ from embed_core G A P hp e ⟨p,ip,c⟩]
    simp only [coord,mid,compareLe]
    simp; omega
  · rw [embed_side]
    cases b <;> simp only [portId,coord,gapIndex,compareLe] <;> omega

theorem local_order (hp : 0 < P) (ip : InLock G A e p) (iq : InLock G A e q)
    (lt : coord s (embed G A P hp e p) < coord s (embed G A P hp e q)) :
    if asc s e then indexAt G A e p < indexAt G A e q
    else indexAt G A e q < indexAt G A e p := by
  have u := s.unit e
  have x : indexAt G A e V.x = 0 := rfl
  have y : 0 < indexAt G A e V.y := by simp [indexAt,pos]
  rcases interior_or_side ip with c|⟨a,rfl⟩
  · rw [show embed G A P hp e p = _ from embed_core G A P hp e ⟨p,ip,c⟩] at lt
    have lo : 1 ≤ indexAt G A e p := above_zero (G := G) (A := A) (e := e) ⟨p,ip,c⟩
    have := less_y (G := G) (A := A) (e := e) ⟨p,ip,c⟩
    rcases interior_or_side iq with d|⟨b,rfl⟩
    · rw [show embed G A P hp e q = _ from embed_core G A P hp e ⟨q,iq,d⟩] at lt
      have := less_y (G := G) (A := A) (e := e) ⟨q,iq,d⟩
      simp only [coord,mid,compare] at lt
      split_ifs at * <;> omega
    · rw [embed_side] at lt
      cases b <;> simp only [portId,coord,mid,gapIndex,compare,side,asc,Bool.false_eq_true,ite_true,ite_false] at lt ⊢ <;>
        split_ifs at * <;> omega
  · rw [embed_side] at lt
    rcases interior_or_side iq with d|⟨b,rfl⟩
    · rw [show embed G A P hp e q = _ from embed_core G A P hp e ⟨q,iq,d⟩] at lt
      have lo : 1 ≤ indexAt G A e q := above_zero (G := G) (A := A) (e := e) ⟨q,iq,d⟩
      have := less_y (G := G) (A := A) (e := e) ⟨q,iq,d⟩
      cases a <;> simp only [portId,coord,mid,gapIndex,compare,side,asc,Bool.false_eq_true,ite_true,ite_false] at lt ⊢ <;>
        split_ifs at * <;> omega
    · rw [embed_side] at lt
      cases a <;> cases b <;> simp [portId,coord,compare,side,asc] at lt ⊢ <;>
        split_ifs <;> omega

theorem no_between {x : W} {i j : Fin (2*P)} (step : i.val+1 = j.val ∨ j.val+1 = i.val)
    (u : Node G A P) :
    ¬ (coord s (A := A) (inl (x,i)) < coord s u ∧ coord s u < coord s (A := A) (inl (x,j))) := by
  rcases u with ⟨y,k⟩|⟨g,v⟩ <;> simp only [coord,compare,mid] <;> omega

theorem no_base {k : ℤ} {w z : Point} (l : markAt k 0 ≤ w) (r : z ≤ markAt (k+1) 0)
    (j : ℤ) : ¬ (w < markAt j 0 ∧ markAt j 0 < z) := by
  rintro ⟨a,b⟩
  have := compare.mp (lt_of_le_of_lt l a)
  have := compare.mp (lt_of_lt_of_le b r)
  omega

theorem lock_cross (hp : 0 < P) (ip : InLock G A e p) (iq : InLock G A e q)
    (ir : InLock G A f r) (it : InLock G A f t) (u : Adj p q) (v : Adj r t) :
    ¬ (coord s (embed G A P hp e p) < coord s (embed G A P hp f r) ∧
       coord s (embed G A P hp f r) < coord s (embed G A P hp e q) ∧
       coord s (embed G A P hp e q) < coord s (embed G A P hp f t)) := by
  rintro ⟨a,b,c⟩
  have ef := compare.mp (lt_of_le_of_lt (between s hp ip).1
    (lt_of_lt_of_le (lt_trans a (lt_trans b c)) (between s hp it).2))
  have fe := compare.mp (lt_of_le_of_lt (between s hp ir).1
    (lt_of_lt_of_le b (between s hp iq).2))
  obtain rfl : e = f := s.distinct (by omega)
  have i := local_order s hp ip ir a
  have j := local_order s hp ir iq b
  have k := local_order s hp iq it c
  split_ifs at i j k
  · exact noncrossing ip iq ir it u v ⟨i,j,k⟩
  · exact noncrossing it ir iq ip v.rev u.rev ⟨k,j,i⟩

def drawing (A : ℕ) (hp : 0 < P) : Drawing (graph G A P hp).edge where
  loc := coord s
  unique := unique_coord s
  planar := by
    intro i j k l u v
    change Link G A P hp i j at u
    change Link G A P hp k l at v
    rintro ⟨a,b,c⟩
    cases u with
    | path w i j step => exact no_between s (x := w) step k ⟨a,b⟩
    | plain w z _ adj =>
      cases v with
      | path x i j step => exact no_between s (A := A) (x := x) step _ ⟨b,c⟩
      | plain x y _ adj' =>
        apply s.nested adj adj'
        simp only [portId,coord,compare] at a b c
        omega
      | lock f r t ir it _ _ =>
        exact no_base (between s hp ir).1 (between s hp it).2 (s.rank z) ⟨b,c⟩
    | lock e p q ip iq ad _ =>
      cases v with
      | path x i j step => exact no_between s (A := A) (x := x) step _ ⟨b,c⟩
      | plain x y _ _ => exact no_base (between s hp ip).1 (between s hp iq).2 (s.rank x) ⟨a,b⟩
      | lock f r t ir it ad' _ => exact lock_cross s hp ip iq ir it ad ad' ⟨a,b,c⟩

end Mobile.Board.Build
