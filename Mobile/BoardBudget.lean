module
public import Mobile.BoardSelect

@[expose] public section
/-! # The external sum and all payment guards -/
namespace Mobile.Physical
open Score Zigzag
variable (P : Program) (D : Int)

def raw (h i : Int) (w : Tape) (k : Int) :=
  match w k with
  | none => 0
  | some b => if onR h i k then (P.table k b).r else (P.table k b).l

def term (h i : Int) (w : Tape) (k : Int) :=
  match w k with
  | none => -2*D
  | some b => if onR h i k then (P.table k b).r else (P.table k b).l

def U (z : Z) := 1 + ((indices P.length).map (raw P z.h z.i z.w)).sum

def outside (h i : Int) (w : Tape) :=
  1 + value P D (h,0) + ((indices P.length).map (term P D h i w)).sum

def cash (z : Z) := 6*D + outside P D z.h z.i z.w + value P D (vertex z)

def other (h j : Int) (s : Bool) (w : Tape) :=
  -2*D + (P.table j s).f ≤ outside P D h (j-1) w

variable {P D} {z : Z} {pad : Bits}

theorem raw_bound (large : Large P D) (z : Z) {j} (ch : Channel P.scan j) (s : Bool) :
    -D < U P z ∧ U P z < D ∧
    -D < U P z - (P.table j s).f ∧ U P z - (P.table j s).f < D := by
  obtain ⟨B,h,b,hh⟩ := large
  let f := raw P z.h z.i z.w
  have bound (l : List Int) (ok : ∀ i ∈ l, Channel P.scan i) :
      -((l.length:Int)*B) ≤ (l.map f).sum ∧ (l.map f).sum ≤ (l.length:Int)*B := by
    induction l with
    | nil => simp
    | cons k ks ih =>
      have t : -B ≤ f k ∧ f k ≤ B := by
        dsimp [f,raw]
        cases z.w k with
        | none => simp; omega
        | some v =>
          have := hh k (ok k List.mem_cons_self) v
          simp only; split <;> omega
      have := ih (fun i hi => ok i (List.mem_cons_of_mem k hi))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one,
        Int.add_mul,Int.one_mul]
      omega
  have hsum := bound (indices P.length) (fun _ h => mem_indices.mp h)
  have := hh j ch s
  rw [Int.add_mul,Int.one_mul] at b
  rw [show (indices P.length).length = P.length by simp [indices]] at hsum
  unfold U
  dsimp [f] at hsum
  omega

theorem raw_margin (large : Large P D) (z : Z) : -D < U P z ∧ U P z < D := by
  have t := raw_bound large z (j := 1) (by have := P.scan.length; unfold Channel; omega) false
  exact ⟨t.1,t.2.1⟩

def loss (D : Int) (w : Tape) (k : Int) := if w k = none then 2*D else 0
def totalLoss (P : Program) (D : Int) (z : Z) :=
  ((indices P.length).map (loss D z.w)).sum - value P D (z.h,0)

theorem split_sum (P : Program) (D : Int) (z : Z) :
    outside P D z.h z.i z.w = U P z - totalLoss P D z := by
  have aux (l : List Int) :
      (l.map (term P D z.h z.i z.w)).sum =
      (l.map (raw P z.h z.i z.w)).sum - (l.map (loss D z.w)).sum := by
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      unfold term raw loss
      cases z.w j <;> simp only [ite_true,reduceCtorEq,ite_false] <;> omega
  unfold outside U totalLoss
  rw [aux]; omega

theorem loss_cases {w : Tape} (d : 0 < D) (l : List Int) (nodup : l.Nodup) :
    ((∀ j ∈ l, w j ≠ none) ∧ (l.map (loss D w)).sum = 0) ∨
    ((∃ j ∈ l, w j = none ∧ (∀ k ∈ l, w k = none → j = k)) ∧ (l.map (loss D w)).sum = 2*D) ∨
    ((∃ j ∈ l, ∃ k ∈ l, j ≠ k ∧ w j = none ∧ w k = none) ∧ 4*D ≤ (l.map (loss D w)).sum) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nodup
    simp only [List.map_cons,List.sum_cons,List.mem_cons]
    by_cases empty : w i = none
    · rw [show loss D w i = 2*D by simp [loss,empty]]
      rcases ih nd with ⟨cl,h⟩|⟨⟨j,hj,hj',_⟩,h⟩|⟨⟨j,hj,k,hk,ne,a,b⟩,h⟩
      · exact .inr (.inl ⟨⟨i,.inl rfl,empty,by grind⟩,by omega⟩)
      · exact .inr (.inr ⟨⟨i,.inl rfl,j,.inr hj,by grind,empty,hj'⟩,by omega⟩)
      · exact .inr (.inr ⟨⟨j,.inr hj,k,.inr hk,ne,a,b⟩,by omega⟩)
    · rw [show loss D w i = 0 by simp [loss,empty]]
      rcases ih nd with ⟨cl,h⟩|⟨⟨j,hj,hj',one⟩,h⟩|⟨⟨j,hj,k,hk,ne,a,b⟩,h⟩
      · exact .inl ⟨by grind,by omega⟩
      · exact .inr (.inl ⟨⟨j,.inr hj,hj',by grind⟩,by omega⟩)
      · exact .inr (.inr ⟨⟨j,.inr hj,k,.inr hk,ne,a,b⟩,by omega⟩)

theorem loss_total (large : Large P D) (h : WF P pad z) :
    (totalLoss P D z = 0 ∧ End P.scan z.h ∧ (∀ j, z.w j ≠ none) ∧ Alone z.w) ∨
    (totalLoss P D z = 2*D ∧ good P.scan z ∧ Alone z.w ∧
      (¬End P.scan z.h ↔ ∀ j, z.w j ≠ none)) ∨
    (4*D ≤ totalLoss P D z ∧ ¬(good P.scan z ∧ Alone z.w)) := by
  have inside (k) (miss : z.w k = none) : k ∈ indices P.length := by
    apply mem_indices.mpr
    by_contra outside
    have := h.fixed k outside
    rw [miss] at this
    contradiction
  have nd : (indices P.length).Nodup := (increasing P.length).imp (by intro i j lt; omega)
  have := large.pos
  simp only [totalLoss,value,show (0:Int) ≠ 2 by decide,ite_true]
  rcases loss_cases (w := z.w) large.pos _ nd with
      ⟨cl,eq⟩|⟨⟨j,_,miss,one⟩,eq⟩|⟨⟨j,_,k,_,ne,a,b⟩,high⟩
  · have clear : ∀ j, z.w j ≠ none := fun j f => cl j (inside j f) f
    have single : Alone z.w := fun j _ f => (clear j f).elim
    split
    · exact .inl ⟨by omega,‹_›,clear,single⟩
    · exact .inr (.inl ⟨by omega,.inr clear,single,iff_of_true ‹_› clear⟩)
  · have single : Alone z.w := fun i k hi hk =>
      (one i (inside i hi) hi).symm.trans (one k (inside k hk) hk)
    split
    · rename_i e
      exact .inr (.inl ⟨by omega,.inl e,single,⟨fun ne => (ne e).elim,
        fun cl => (cl j miss).elim⟩⟩)
    · right; right
      exact ⟨by omega,fun ⟨g,_⟩ => g.elim (by assumption) (fun cl => cl j miss)⟩
  · right; right
    exact ⟨by split <;> omega,fun f => ne (f.2 j k a b)⟩

theorem clean_cut {j : Int} (eq : z.i = j-1) (mark : z.h = j)
    (clean : ∀ k, z.w k ≠ none) :
    U P z = P.scan.score (readBits z.w) j := by
  rw [← P.score_at_cut _ (.inl ⟨eq,mark⟩)]
  unfold U
  congr 2
  apply List.map_congr_left; intro k _
  unfold raw readBits
  cases h : z.w k with
  | none => exact (clean k h).elim
  | some b => rfl

theorem affordable (large : Large P D) (h : WF P pad z) (e : E P)
    (idx : e.val.1 = z.i) :
    offset P D e.val ≤ outside P D z.h z.i z.w ↔
    good P.scan z ∧ Alone z.w ∧
    ((e.val.2 = 0 ∨ e.val.2 = 2) →
      -2*D + (P.table (z.i+1) (decide (e.val.2 = 2))).f ≤ outside P D z.h z.i z.w) := by
  have := offset_bound large e.property
  have := split_sum P D z
  have := raw_margin large z
  have := large.pos
  constructor
  · intro pay
    have enabled : good P.scan z ∧ Alone z.w := by
      rcases loss_total large h with ⟨_,u,_,v⟩ | ⟨_,u,v,_⟩ | ⟨bad,_⟩
      · exact ⟨.inl u,v⟩
      · exact ⟨u,v⟩
      · omega
    refine ⟨enabled.1,enabled.2,fun entrance => ?_⟩
    simpa [offset,entrance,idx] using pay
  · rintro ⟨g,a,t⟩
    unfold offset
    split
    · rw [idx]; apply t; assumption
    · rcases loss_total large h with ⟨eq,_⟩ | ⟨eq,_⟩ | ⟨_,bad⟩
      · omega
      · omega
      · exact (bad ⟨g,a⟩).elim

theorem entrance (large : Large P D) (off : P.other = other P D) (h : WF P pad z)
    (ch : Channel P.scan (z.i+1)) (g : good P.scan z) (s : Bool) :
    enter P.scan z.h (z.i+1) s z.w ↔
      -2*D + (P.table (z.i+1) s).f ≤ outside P D z.h z.i z.w := by
  have pay : P.scan.other z.h (z.i+1) s z.w ↔
      -2*D + (P.table (z.i+1) s).f ≤ outside P D z.h z.i z.w := by
    change P.other _ _ _ _ ↔ _
    rw [off]
    simp [other]
  unfold enter
  rw [pay]
  have noMark : z.i+1 = z.h → ¬End P.scan z.h := by
    unfold End
    unfold Channel at ch
    omega
  by_cases eq : z.i+1 = z.h
  · have clean := g.resolve_left (noMark eq)
    have cut := clean_cut (P := P) (j := z.i+1) (by omega) eq.symm clean
    have loss : totalLoss P D z = 2*D := by
      rcases loss_total large h with ⟨_,e,_⟩|⟨l,_⟩|⟨_,bad⟩
      · exact (noMark eq e).elim
      · exact l
      · exact (bad ⟨g,fun k _ f => (clean k f).elim⟩).elim
    have := split_sum P D z
    have th : P.scan.threshold (z.i+1) s = (P.table (z.i+1) s).f := rfl
    have := noMark eq
    simp only [this,eq,false_and,false_or,true_and] at *
    omega
  · have enough (e : End P.scan z.h) (clear : ∀ j, z.w j ≠ none) :
        -2*D + (P.table (z.i+1) s).f ≤ outside P D z.h z.i z.w := by
      have := raw_bound large z ch s
      have := split_sum P D z
      have := large.pos
      rcases loss_total large h with ⟨l,_⟩|⟨_,_,_,no⟩|⟨_,bad⟩
      · omega
      · exact (no.mpr clear e).elim
      · exact (bad ⟨g,fun k _ f => (clear k f).elim⟩).elim
    grind

end Mobile.Physical
