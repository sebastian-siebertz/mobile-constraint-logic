module
public import Mobile.Realize
public import Mobile.Score
public import Mobile.Edits

/-! # Interface between blocks and the channel array
The hypotheses here are static identities for the two indexings. No
condition on walks is assumed. Channel arrays may forget unused entries
in the raw functions representing a block.
-/
@[expose] public section
namespace Mobile
open Relation Zigzag Score
abbrev Blocks := List Layout.Bits

structure Encoding (H : Words.Digraph) [DecidableRel H] (q n : Nat) (P : Program) where
  pack : Blocks → Bits
  unpack : Bits → Blocks
  valid : ∀ l, l.length = n → Valid P.scan (pack l)
  labels : ∀ l, l.length = n →
    (indices P.length).map (P.chosen (pack l)) = Layout.labels H q l
  read : ∀ x, (indices P.length).map (P.chosen x) = Layout.labels H q (unpack x)
  top : ∀ l, l.length = n → Realize.top H q (unpack (pack l)) = Realize.top H q l
  bottom : ∀ l, l.length = n → Realize.bottom H q (unpack (pack l)) = Realize.bottom H q l
  even : ∀ l r, l.length = n → l.map Layout.Bits.upper = r.map Layout.Bits.upper →
    ∀ j, pack l j ≠ pack r j → CanEdit P.scan 0 j
  odd : ∀ l r, l.length = n → l.map Layout.Bits.lower = r.map Layout.Bits.lower →
    ∀ j, pack l j ≠ pack r j → CanEdit P.scan P.scan.last j
  noTop : ∀ x y, (∀ j, x j ≠ y j → CanEdit P.scan 0 j) →
    Realize.top H q (unpack x) = Realize.top H q (unpack y)
  noBottom : ∀ x y, (∀ j, x j ≠ y j → CanEdit P.scan P.scan.last j) →
    Realize.bottom H q (unpack x) = Realize.bottom H q (unpack y)

namespace Encoding
variable {H : Words.Digraph} [DecidableRel H] {q n : Nat} {P : Program}
variable (D : Encoding H q n P)

def raw : Realize.State → Blocks
  | .left xs | .right xs => xs

def page : Realize.State → Page
  | .left xs => (0,D.pack xs)
  | .right xs => (P.scan.last,D.pack xs)

def decode (p : Page) : Words.Page :=
  let xs := D.unpack p.2
  if p.1 = 0 then .left (Realize.top H q xs) (Realize.bottom H q xs)
  else .right (Realize.top H q xs) (Realize.bottom H q xs)

theorem forward {s t} (size : (raw s).length = n) (r : Realize.Move H q s t) :
    (raw t).length = n ∧ Walk (Rewrite P.scan) (D.page s) (D.page t) := by
  cases r with
  | lower e =>
    have := congrArg List.length e
    simp only [List.length_map] at this
    exact ⟨this.symm.trans size,.one (.rewrite (.inl rfl) (D.even _ _ size e))⟩
  | upper e =>
    have := congrArg List.length e
    simp only [List.length_map] at this
    exact ⟨this.symm.trans size,.one (.rewrite (.inr rfl) (D.odd _ _ size e))⟩
  | across h => exact ⟨size,.one (.cross ((P.pass_iff _).mpr (by simp only [raw] at size; rw [D.labels _ size]; exact h)))⟩
  | back h => exact ⟨size,.rev (.one (.cross ((P.pass_iff _).mpr (by simp only [raw] at size; rw [D.labels _ size]; exact h))))⟩

theorem backward (hq : 0 < q) {s t} (r : Rewrite P.scan s t) :
    Words.RowMove q H (D.decode s) (D.decode t) ∧ Words.RowMove q H (D.decode t) (D.decode s) := by
  have ne : P.scan.last ≠ 0 := by have := P.scan.length; omega
  cases r with
  | rewrite e m =>
    rcases e with rfl|rfl
    · simp only [decode,ite_true,D.noTop _ _ m]
      exact ⟨.lower,.lower⟩
    · simp only [decode,ne,ite_false,D.noBottom _ _ m]
      exact ⟨.upper,.upper⟩
  | @cross x pass =>
    have c := (P.pass_iff_cross x H q _ hq (D.read x)).mp pass
    simp only [decode,ne,ite_false,ite_true]
    exact ⟨.across c,.back c⟩

theorem size_initial (w : Words.Word) : (raw (Realize.initialState w)).length = w.length := by
  simp [raw,Realize.initialState,Realize.write,Realize.combine,Realize.mask,Realize.blank]

theorem decode_initial (hq : 0 < q) (w : Words.Word) (hw : Words.Valid q H none w)
    (len : w.length = n) : D.decode (D.page (Realize.initialState w)) = Words.start w := by
  rw [← Realize.project_initial H q hq w hw]
  have sz := (size_initial w).trans len
  simp only [raw,Realize.initialState] at sz
  simp only [decode,page,Realize.initialState,Realize.project,ite_true,D.top _ sz,D.bottom _ sz]

def start (w : Words.Word) := endpoint (D.page (Realize.initialState w))

theorem word_iff_zigzag (hq : 0 < q) (u v : Words.Word) (hu : Words.Valid q H none u)
    (hv : Words.Valid q H none v) (lu : u.length = n) (lv : v.length = n) :
    ReflTransGen (Words.Change q H) u v ↔ Walk (Arc P.scan) (D.start u) (D.start v) := by
  have sz := (size_initial u).trans lu
  unfold start
  rw [whole_row_scan P.scan (.inl rfl) (.inl rfl) (D.valid _ sz)]
  constructor
  · intro w
    have aux {a b} (r : ReflTransGen (Realize.Move H q) a b) (l : (raw a).length = n) :
        (raw b).length = n ∧ Walk (Rewrite P.scan) (D.page a) (D.page b) := by
      induction r with
      | refl => exact ⟨l,.refl⟩
      | tail _ step ih =>
        have m := D.forward ih.1 step
        exact ⟨m.1,ih.2.trans m.2⟩
    exact (aux ((Realize.word_iff_scan_moves H q hq u v hu hv).mp w) sz).2
  · intro w
    rw [Words.word_iff_rows,← D.decode_initial hq u hu lu,← D.decode_initial hq v hv lv]
    have aux {a b} (r : Walk (Rewrite P.scan) a b) :
        ReflTransGen (Words.RowMove q H) (D.decode a) (D.decode b) := by
      induction r with
      | refl => exact .refl
      | next _ step ih => exact ih.tail (step.elim (fun h => (D.backward hq h).1)
          (fun h => (D.backward hq h).2))
    exact aux w

end Encoding
end Mobile
