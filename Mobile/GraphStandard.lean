module
public import Mobile.GraphAssembly

/-! # Standard encodings in the finite graph

The hypotheses on coordinates below mention only the bit patterns.
The projected orientation, amounts of free space and capacity bounds
are derived from those patterns.
-/
@[expose] public section
noncomputable section
namespace Mobile.Board.Build
open Interlock Sum Finset
open scoped Classical

theorem entry_count (bs : Path.Bits) :
    ∑ i ∈ range bs.length, entry bs i = (bs.count true : ℤ) := by
  induction bs with
  | nil => simp
  | cons c cs ih =>
    rw [List.length_cons,sum_range_succ']
    simp only [entry,ih]
    cases c <;> simp

variable {W E : Type} (G : Board W E) (A P : ℕ) (hp : 0 < P)
    (ne : ∀ e, G.port e false ≠ G.port e true)
    [Fintype W] [Fintype E]

theorem path_deficit (L : (graph G A P hp).Placement) (w : W) (d : ℕ)
    (hd : d ≤ P)
    (path : ∀ i, (L.occ (.inl (w,i)) : ℤ) = entry (Path.standard P d) i.val) :
    (view G A P hp L).free (.inl w) = d := by
  obtain ⟨hl,hn,_⟩ := Path.standard_spec P d hd
  have eq : ((∑ i : Fin (2*P), L.occ (.inl (w,i)) : ℕ) : ℤ) = (P-d : ℕ) := by
    rw [cast_sum]
    simp only [path,Fin.sum_univ_eq_sum_range (entry (Path.standard P d))]
    simpa only [hl,hn] using entry_count (Path.standard P d)
  simp only [view]
  omega

include ne in
theorem lock_read (L : (graph G A P hp).Placement) (e : E) (t : Interlock.Placement)
    (core : ∀ l : Core G A e, (L.occ (.inr ⟨e,l⟩) : ℤ) = t l.val) :
    head (CapL G A e) (CapR G A e) (localState G A P hp L e) =
      head (CapL G A e) (CapR G A e) t ∧
    G.amount A e (localState G A P hp L e) = G.amount A e t := by
  let s := localState G A P hp L e
  have agree (p : V) (ip : InLock G A e p) (m : interior p = 1) : s p = t p := by
    let l : Core G A e := ⟨p,ip,m⟩
    change localState G A P hp L e l.val = t l.val
    rw [localState_embed G A P hp ne _ _ _ l.property.1,embed_core,core]
  have equal (r : Bank) : excess (CapL G A e) (CapR G A e) s r =
      excess (CapL G A e) (CapR G A e) t r := by
    unfold excess
    rw [← sum_count,← sum_count]
    exact congrArg (fun z => z - _) (sum_congr rfl fun i _ => agree _ i.isLt rfl)
  change head _ _ s = _ ∧ G.amount A e s = _
  constructor
  · rw [head,head,equal]
  · change load (CapL G A e) (CapR G A e) s = load (CapL G A e) (CapR G A e) t
    rw [load,load,equal,equal,equal,agree .h trivial rfl,
      agree .u trivial rfl,agree .v trivial rfl]

include ne in
theorem standard_lock (S : State W E) (L : (graph G A P hp).Placement) (e : E)
    (locks : ∀ l : Core G A e, (L.occ (.inr ⟨e,l⟩) : ℤ) =
      place (CapL G A e) (CapR G A e)
        (if S.h e then fullY (CapL G A e) (CapR G A e) else fullX (CapL G A e)) l.val) :
    head (CapL G A e) (CapR G A e) (localState G A P hp L e) = side (S.h e) ∧
    G.amount A e (localState G A P hp L e) = (A : ℤ) + G.cost e (S.h e) := by
  obtain ⟨hh,amount⟩ := lock_read G A P hp ne L e _ locks
  rw [hh,amount]
  cases S.h e with
  | false =>
    obtain ⟨_,cnt,_,dir,_⟩ := fullX_spec (CapL G A e) (CapR G A e)
    exact ⟨dir,cnt.trans (by simp [CapL])⟩
  | true =>
    have pos : 0 < CapR G A e := by have := G.positive e true; unfold CapR; omega
    obtain ⟨_,cnt,_,dir,_⟩ := fullY_spec (CapL G A e) (CapR G A e) pos
    exact ⟨dir,cnt.trans (by simp [CapR])⟩


include ne in
theorem standard {C : ℕ} (size : P = A+C) (S : State W E) (L : (graph G A P hp).Placement)
    (good : G.Admissible C S)
    (path : ∀ w i, (L.occ (.inl (w,i)) : ℤ) =
      entry (Path.standard P (if w = S.v then A + S.q else 0)) i.val)
    (locks : ∀ e l, (L.occ (.inr ⟨e,l⟩) : ℤ) =
      place (CapL G A e) (CapR G A e)
        (if S.h e then fullY (CapL G A e) (CapR G A e) else fullX (CapL G A e)) l.val) :
    (assembly G A P hp ne).ok L ∧ G.Encodes A S ((assembly G A P hp ne).view L) := by
  have lock := fun e => standard_lock G A P hp ne S L e (locks e)
  have bound : S.q ≤ C := by have := good.1; unfold total at this; omega
  have safe : ok G A P hp L := by
    intro e _
    rw [(lock e).1]
    have eq := (lock e).2
    unfold amount at eq
    unfold CapL CapR
    rw [eq]
    cases S.h e <;> simp [side,capacity]
  refine ⟨safe,good.2,?_,?_,?_,?_⟩
  · funext e
    change (view G A P hp L).h e = S.h e
    simp only [view,(lock e).1]
    cases S.h e <;> simp [side]
  · apply path_deficit G A P hp L S.v _ (by omega)
    simpa using path S.v
  · intro w diff
    apply path_deficit G A P hp L w _ (by omega)
    simpa [diff] using path w
  · intro e
    change (view G A P hp L).free (.inr e) = _
    have := loadEq G A P hp L safe e
    rw [(lock e).2] at this
    have := G.gap_add S.h e
    omega

end Mobile.Board.Build
