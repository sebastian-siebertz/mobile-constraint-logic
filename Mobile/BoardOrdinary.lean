module
public import Mobile.BoardBudget

@[expose] public section
/-! # The ordinary edges as swaps of selections -/
namespace Mobile.Physical
open Score Zigzag
variable {P : Program} {D : Int} {pad : Bits} {z y : Z}
variable {h i j : Int} {w t : Tape} {s : Bool} {a : Option Bool}

def rp : Option Bool → Pos
  | none => .P
  | some b => .R b

theorem rp_eq (a) : depth (rp a) = rdepth a := by
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

theorem lp_eq (s) : depth (.L s) = ldepth (some s) := by cases s <;> rfl

inductive Swap (P : Program) : Z → Z → Prop where
  | zig {h i : Int} {w : Tape} : (i = h+1 ∨ h = i+1) →
      Swap P ⟨h,i,.centre,w⟩ ⟨i,h,.centre,w⟩
  | across {j h : Int} {w t : Tape} {s : Bool} {a : Option Bool} : Channel P.scan j → j % 2 = h % 2 →
      w j = some s → t j = a → (a = none ∨ a = some s) → (∀ k, k ≠ j → w k = t k) →
      Swap P ⟨h,j-1,rp a,w⟩ ⟨h,j+1,.L s,t⟩

theorem Swap.arc (bits : ∀ j, P.mutableBit j) (swap : Swap P z y) : Arc P.scan z y := by
  cases swap with
  | zig f => exact .zig f
  | @across j h w t s a ch par old new matchok same =>
    cases a with
    | none =>
      have : erase w j = t := by
        funext k
        by_cases ne : k = j
        · simp [ne,new]
        · simp [erase,ne,same k ne]
      rw [← this]
      exact .write ch (bits j) par old
    | some b =>
      have e : w = t := by funext k; by_cases eq : k = j <;> grind
      -- A match of different bits is not an edge.
      subst t
      have : b = s := by grind
      subst b
      exact .link ch par old

theorem across_side (par : j % 2 = h % 2) {k : Int} (ne : k ≠ j) :
    onR h (j-1) k ↔ onR h (j+1) k := by
  unfold onR
  split <;> omega

theorem zig_side (adj : i = h+1 ∨ h = i+1) (k) :
    onR h i k ↔ onR i h k := by
  unfold onR
  split <;> split <;> omega

theorem Swap.wf (swap : Swap P z y) : WF P pad z ↔ WF P pad y := by
  cases swap with
  | @zig h i w adj =>
    constructor
    · rintro ⟨agent,mark,par,fix,pend⟩
      simp only [Allowed,vertex,depth] at *
      exact ⟨by simp [Allowed,vertex,depth]; omega, by simp only; omega,
        Ne.symm par,fix,fun k e => (zig_side adj k).mp (pend k e)⟩
    · rintro ⟨agent,mark,par,fix,pend⟩
      simp only [Allowed,vertex,depth] at *
      exact ⟨by simp [Allowed,vertex,depth]; omega, by simp only; omega,
        Ne.symm par,fix,fun k e => (zig_side adj k).mpr (pend k e)⟩
  | @across j h w t s a ch par old new _ same =>
    have fx : (∀ k, ¬Channel P.scan k → w k = some (pad k)) ↔
        (∀ k, ¬Channel P.scan k → t k = some (pad k)) := by
      constructor <;> intro H k nk
      · rw [← same k (by grind)]; exact H k nk
      · rw [same k (by grind)]; exact H k nk
    unfold Channel at ch
    have := rdepth_range a
    have := ldepth_range (some s)
    constructor
    · rintro ⟨_,mark,_,fix,pend⟩
      refine ⟨by simp only [Allowed,vertex,lp_eq]; omega,mark,by simp only; omega,fx.mp fix,?_⟩
      intro k zero
      change t k = none at zero
      by_cases eq : k = j
      · subst k; simp [onR,par]
      exact (across_side par eq).mp (pend k ((same k eq).trans zero))
    · rintro ⟨_,mark,_,fix,pend⟩
      refine ⟨by simp only [Allowed,vertex,rp_eq]; omega,mark,by simp only; omega,fx.mpr fix,?_⟩
      intro k zero
      change w k = none at zero
      have ne : k ≠ j := by grind
      exact (across_side par ne).mpr (pend k ((same k ne).symm.trans zero))

theorem Swap.link (swap : Swap P z y) :
    Link (vertex z) (vertex y) ∨ Link (vertex y) (vertex z) := by
  cases swap with
  | @zig h i w adj =>
    rcases adj with rfl|rfl
    · exact .inr (.zig _)
    · exact .inl (.zig _)
  | @across j h w t s a _ _ _ _ valid _ =>
    left
    rcases valid with rfl|rfl <;> cases s
    · exact .write0 j
    · exact .write1 j
    · exact .match0 j
    · exact .match1 j

theorem Swap.same (swap : Swap P z y) : sel z = sel y := by
  funext k
  cases swap with
  | @zig h i w adj =>
    simp only [sel,depth,zig_side adj]
    split <;> split <;> simp_all
  | @across j h w t s a _ par old new _ on =>
    by_cases plus : k = j+1
    · subst k
      simp [sel,show j+1 ≠ h by omega,lp_eq,onR,old]
      split <;> omega
    by_cases minus : k = j-1
    · subst k
      simp [sel, show j-1 ≠ h by omega, rp_eq,onR,par,new]
      omega
    have ne1 : k+1 ≠ j := by omega
    have ne2 : k-1 ≠ j := by omega
    simp [sel,plus,minus,on _ ne1,on _ ne2,across_side par ne1]

theorem swap_sum {l : List Int} (nd : l.Nodup) (inL : j ∈ l)
    {f g : Int → Int} (same : ∀ k, k ≠ j → f k = g k) :
    (l.map f).sum + g j = (l.map g).sum + f j := by
  induction l with
  | nil => simp at inL
  | cons k ks ih =>
    obtain ⟨fresh,ok⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp inL with eq|occ
    · subst k
      have e : ks.map f = ks.map g := List.map_congr_left (by
        intro a ha; exact same a (by grind))
      simp only [List.map_cons,List.sum_cons,e]; omega
    · have := ih ok occ
      simp only [List.map_cons,List.sum_cons,same k (by grind)]
      omega

theorem Swap.money (D : Int) (swap : Swap P z y) : cash P D z = cash P D y := by
  cases swap with
  | @zig h i w adj =>
    have e : term P D h i w = term P D i h w := by
      funext k
      simp [term,zig_side adj]
    simp only [cash,outside,vertex,depth,e]
    omega
  | @across j h w t s a ch par old new _ on =>
    have same : ∀ k, k ≠ j → term P D h (j-1) w k = term P D h (j+1) t k := by
      intro k ne
      simp [term,on k ne,across_side par ne]
    have eq := swap_sum (j := j) ((increasing P.length).imp (by intro i j lt; omega))
      (mem_indices.mpr ch) same
    have e1 : value P D (j-1,depth (rp a)) = term P D h (j+1) t j := by
      have right : onR h (j+1) j := by simp [onR,par]
      cases a with
      | none => simp [value,rp,depth,term,new]
      | some b => cases b <;> simp [value,rp,depth,term,new,right]
    have e2 : value P D (j+1,depth (.L s)) = term P D h (j-1) w j := by
      have left : ¬onR h (j-1) j := by simp [onR,par]
      cases s <;> simp [value,depth,term,old,left]
    simp only [cash,outside,vertex,e1,e2]
    omega

end Mobile.Physical
