module
public import Mobile.RoutineBase

/-! # Lifting the private supply path and one interlock together -/
@[expose] public section
noncomputable section
namespace Mobile.Board.Build
open Interlock Sum Path
open scoped Classical
variable {W E : Type} {G : Board W E} {A P : ℕ} {hp : 0 < P}

variable {e : E} {h : E → Bool} {s t : Placement} {α β : Bits} {b : Bool}

def insert (P : ℕ) (x : W) (z : V) (s : Placement) (α : Bits) : Line W :=
  fun w i => if w = x then match i with
                           | 0 => s z
                           | k+1 => entry α k
              else std P 0 i

def replace (h : E → Bool) (G : Board W E) (A : ℕ) (e : E) (s : Placement) : Locks E :=
  fun j => if j = e then s else full G A h j

abbrev Ready (G : Board W E) (A P : ℕ) (e : E) (b : Bool) :=
  Local (CapL G A e) (CapR G A e) P (side b)

theorem port_side (b : Bool) : Interlock.port (side b) := by cases b <;> simp [Interlock.port,side]

theorem load_ok (av : G.Available h (G.port e (h e)))
    (hs : Ready G A P e (h e) s α) :
    Checks G A (insert P (G.port e (h e)) (side (h e)) s α) (replace h G A e s) := by
  let x := G.port e (h e)
  let z := side (h e)
  have rg (w i) : 0 ≤ insert P x z s α w i ∧ insert P x z s α w i ≤ 1 := by
    unfold insert
    split
    · cases i
      · exact hs.interlock.bit _
      · exact bit _ _
    · exact bit _ _
  have zj := std_zero (Nat.zero_le P)
  refine ⟨rg,?_,?_,?_,?_⟩
  · intro w i
    unfold insert
    split
    · cases i with
      | zero =>
        change s z + entry α 0 ≤ 1
        have := hs.interlock.bit z
        have := bit α 0
        rcases hs.join with u|u
        · change s z = 0 at u; omega
        · rw [zero u]; omega
      | succ i => exact consecutive hs.bits i
    · exact consecutive (standard_spec _ _ (Nat.zero_le _)).2.2.1 _
  · intro w y n
    have := (hs.interlock.bit z).2
    change insert P x z s α w 0 + insert P x z s α y 0 ≤ 1
    simp only [insert,zj]
    split_ifs with a c <;> first | omega | exact (n (a.trans c.symm)).elim
  · intro j
    by_cases hj : j = e
    · subst j; simpa [replace] using hs.interlock
    · simpa [replace,hj] using (full_legal G A h j).1
  · intro j i occ
    by_cases k : G.port j i = G.port e (h e)
    · rw [← av j i k]
      by_cases hj : j = e
      · subst j
        simp [replace]
        simp [insert,k] at occ
        intro q c m
        have := hs.interlock.bit q
        rcases m with m|m
        · have := hs.interlock.indep m (by rintro u rfl; simp [interior] at c)
          omega
        · have := hs.interlock.indep m (by cases h e <;> simp [side])
          omega
      · simpa [replace,hj] using (full_legal G A h j).2
    · simp [insert,k,zj] at occ

def idx (e : E) (b : Bool) : Node G A P → Option V
  | inl (w,i) => if w = G.port e b then some (match i.val with
                      | 0 => side b
                      | k+1 => V.outside k) else none
  | inr ⟨j,v⟩ => if j = e then some v.val else none

variable {u v : Node G A P} {p q : V}

theorem idx_inner (hp : 0 < P) (hu : idx e b u = some p)
    (n : ∀ i, p ≠ V.outside i) : InLock G A e p ∧ u = embed G A P hp e p := by
  rcases u with ⟨w,⟨_|i,r⟩⟩|⟨j,v⟩
  · simp [idx] at hu
    obtain ⟨rfl,rfl⟩ := hu
    rw [embed_side]; cases b <;> simp [InLock,Inside,side,portId]
  · simp [idx] at hu; exact (n i hu.2.symm).elim
  · simp [idx] at hu
    obtain ⟨rfl,rfl⟩ := hu
    exact ⟨v.property.1,(embed_core _ _ _ _ _ v).symm⟩

theorem idx_outer {i : ℕ} (hu : idx e b u = some (.outside i)) :
    ∃ r : i+1 < 2*P, u = inl (G.port e b,⟨i+1,r⟩) := by
  rcases u with ⟨w,⟨_|k,r⟩⟩|⟨j,v⟩
  · cases b <;> simp [idx,side] at hu
  · simp [idx] at hu
    obtain ⟨rfl,rfl⟩ := hu
    exact ⟨r,rfl⟩
  · simp [idx] at hu
    have := v.property.2
    rw [hu.2] at this; simp [interior] at this

theorem idx_inj (hp : 0 < P) (hu : idx e b u = some p) (hv : idx e b v = some p) :
    u = v := by
  by_cases k : ∃ i, p = V.outside i
  · obtain ⟨i,rfl⟩ := k
    exact (idx_outer hu).choose_spec.trans (idx_outer hv).choose_spec.symm
  push Not at k
  exact (idx_inner hp hu k).2.trans (idx_inner hp hv k).2.symm

theorem idx_adj (hp : 0 < P) (m : LocalAdj (side b) p q)
    (hu : idx e b u = some p) (hv : idx e b v = some q) (ne : u ≠ v) :
    Link G A P hp u v := by
  have z : ∀ i, side b ≠ V.outside i := by cases b <;> simp [side]
  rcases m with ⟨ad,np,nq⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨i,j,rfl,rfl,k⟩
  · obtain ⟨a,rfl⟩ := idx_inner hp hu np
    obtain ⟨c,rfl⟩ := idx_inner hp hv nq
    exact .lock e p q a c ad ne
  · rw [(idx_outer hu).choose_spec,(idx_inner hp hv z).2,embed_side]
    exact .path _ _ _ (.inr rfl)
  · rw [(idx_outer hv).choose_spec,(idx_inner hp hu z).2,embed_side]
    exact .path _ _ _ (.inl rfl)
  · rw [(idx_outer hu).choose_spec,(idx_outer hv).choose_spec]
    apply Link.path
    simp only
    omega

theorem idx_cover (hp : 0 < P) (hs : Ready G A P e b s α)
    (ht : Ready G A P e b t β) (d : localOcc t β p - localOcc s α p ≠ 0) :
    ∃ i : Node G A P, idx e b i = some p := by
  by_cases k : ∃ i, p = V.outside i
  · obtain ⟨i,rfl⟩ := k
    have r : i+1 < 2*P := by
      have := hs.size
      have := ht.size
      by_contra! hi
      simp [localOcc,beyond (show α.length ≤ i by omega),beyond (show β.length ≤ i by omega)] at d
    exact ⟨inl (G.port e b,⟨i+1,r⟩),by simp [idx]⟩
  push Not at k
  have inside : InLock G A e p := by
    cases p <;> simp_all only [InLock,Inside,localOcc] <;> try exact k _ rfl
    rename_i r i
    have := hs.interlock.bit (V.site r i)
    have := ht.interlock.bit (V.site r i)
    by_cases c : s (.site r i) = 1
    · exact hs.interlock.bound r i c
    · exact ht.interlock.bound r i (by omega)
  rcases interior_or_side inside with c|⟨i,rfl⟩
  · exact ⟨inr ⟨e,⟨p,inside,c⟩⟩,by simp [idx]⟩
  · by_cases eq : i = b
    · exact ⟨portId G A P hp (G.port e b),by simp [idx,portId,eq]⟩
    · have r := hs.unused
      have u := ht.unused
      cases i <;> cases b <;> simp_all [opposite,side,localOcc]

def active (G : Board W E) (A : ℕ) (hp : 0 < P) (h : E → Bool) (e : E)
    (s : Placement) (α : Bits) :=
  make G A hp (insert P (G.port e (h e)) (side (h e)) s α) (replace h G A e s)

theorem one_load (hp : 0 < P) (av : G.Available h (G.port e (h e)))
    (hs : Ready G A P e (h e) s α) (ht : Ready G A P e (h e) t β)
    (m : LocalMove (CapL G A e) (CapR G A e) (side (h e)) s α t β) :
    (graph G A P hp).Reach (active G A hp h e s α) (active G A hp h e t β) := by
  obtain ⟨p,q,m,d⟩ := m.concrete (port_side _) hs ht
  apply liftDelta (idx e (h e)) (fun p => localOcc t β p - localOcc s α p)
    (fun _ _ _ => idx_inj hp) (fun _ => idx_cover hp hs ht) _ p q
    (fun _ _ => idx_adj hp m) d
  intro u
  unfold active
  rw [(load_ok av ht).occ,(load_ok av hs).occ]
  rcases u with ⟨w,⟨_|i,r⟩⟩|⟨j,v⟩
  · by_cases eq : w = G.port e (h e)
    · simp [raw,insert,idx,eq]
      cases h e <;> rfl
    · simp [raw,insert,idx,eq]
  · by_cases eq : w = G.port e (h e) <;> simp [raw,insert,idx,eq,localOcc]
  · by_cases eq : j = e
    · simp [raw,replace,idx,eq]
      have := v.property.2
      generalize v.val = r at *
      cases r <;> simp_all only [localOcc,interior,zero_ne_one]
    · simp [raw,replace,idx,eq]

theorem many_load (hp : 0 < P) (av : G.Available h (G.port e (h e)))
    (w : Execute (CapL G A e) (CapR G A e) P (side (h e)) s α t β) :
    (graph G A P hp).Reach (active G A hp h e s α) (active G A hp h e t β) := by
  induction w with
  | start => exact .refl
  | step w m l ih =>
    apply ih.trans
    rcases m with m|m
    · exact one_load hp av w.endState l m
    · exact (graph G A P hp).reverse (one_load hp av l w.endState m)

theorem insert_eq {d : ℕ} (x : W) (hp : 0 < P) (hd : d ≤ P)
    (empty : s (side b) = 0) :
    insert P x (side b) s (tail P d) = single P x d := by
  funext w i
  by_cases eq : w = x
  · cases i <;> simp [insert,single,eq,std,(tail_spec hd hp).1,entry,empty]
  · simp [insert,single,eq]

def encode (G : Board W E) (A : ℕ) (hp : 0 < P) (S : State W E) :=
  make G A hp (single P S.v (A+S.q)) (full G A S.h)

def idle (G : Board W E) (A : ℕ) (hp : 0 < P) (h : E → Bool) (e : E) (x : W) (d : ℕ) :=
  make G A hp (single P x d) (replace h G A e (emptyLock G A e))

theorem loading [Fintype E] {C : ℕ} (hp : 0 < P) (size : P = G.scale C + C)
    (av : G.Available h (G.port e (h e))) (d : ℕ)
    (hd : d + (G.scale C + G.cost e (h e)) ≤ P) :
    (graph G (G.scale C) P hp).Reach
      (idle G (G.scale C) hp h e (G.port e (h e)) d)
      (encode G (G.scale C) hp ⟨h,G.port e (h e),d + G.cost e (h e)⟩) := by
  let a := G.scale C
  have w : Execute (CapL G a e) (CapR G a e) P (side (h e))
      (emptyLock G a e) (tail P d) (full G a h e) (tail P (d + (a + G.cost e (h e)))) := by
    have r := G.local_loading C e false d
    unfold full
    cases eq : h e <;> rw [eq] at hd <;> subst P
    · exact r.1 hd
    · exact r.2 hd
  have start : emptyLock G a e (side (h e)) = 0 := by cases h e <;> rfl
  have finish : full G a h e (side (h e)) = 0 := by unfold full; cases h e <;> rfl
  have same : replace h G a e (full G a h e) = full G a h := by
    funext j; by_cases eq : j = e <;> simp [replace,eq]
  have lift := many_load hp av w
  unfold active at lift
  change d + (a + G.cost e (h e)) ≤ P at hd
  rw [insert_eq _ hp (show d ≤ P by omega) start,insert_eq _ hp hd finish,same,
    show d + (a + G.cost e (h e)) = a + (d + G.cost e (h e)) by omega] at lift
  exact lift

end Mobile.Board.Build
