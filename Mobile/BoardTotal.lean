module
public import Mobile.BoardCoordinates

@[expose] public section
/-! # The conserved value of a left-end configuration

A change in a single channel changes exactly one arrow on its left arm.
Its contribution to the budget changes by precisely the same amount as
the cost at the head of that edge. This holds regardless of reachability.
-/
namespace Mobile.Physical
open Score Zigzag
variable {P : Program} {D : Int} {x y : Bits} {j : Int}

theorem left_value (j : Int) (x : Bits) (P : Program) (D : Int) (ch : Channel P.scan j) :
    term P D 0 1 (fill x) j = (P.table j (x j)).l := by
  have left : ¬ onR 0 1 j := by unfold Channel at ch; unfold onR; split <;> omega
  simp [term,fill,left]

theorem left_sel (P : Program) (x : Bits) (k : Int) (lo : 0 ≤ k) :
    sel (start x) k = if k < 2 then 0 else ldepth (some (x (k-1))) := by
  by_cases e : k < 2
  · have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl|rfl <;> simp [sel,start,endpoint,depth]
  · have side : ¬onR 0 1 (k-1) := by unfold onR; split <;> omega
    have := sel_L (start_ok P x) (k := k-1) side
    simpa [e,fill,start,endpoint] using this

theorem single_edge (ch : Channel P.scan j) : EdgeAt P (j+1,-2) := by
  unfold Channel at ch
  simp only [EdgeAt,Allowed]; omega

theorem initial_head (x : Bits) (ch : Channel P.scan j) :
    (init P D x).h ⟨_,single_edge ch⟩ = !(x j) := by
  change decide ((-2:Int) < sel (start x) (j+1)) = _
  unfold Channel at ch
  rw [left_sel P _ _ (by omega)]
  cases h : x j <;> simp [show ¬j+1 < 2 by omega,ldepth,h]

theorem initial_price (x : Bits) (ch : Channel P.scan j) :
    price P D ⟨_,single_edge ch⟩ ((init P D x).h ⟨_,single_edge ch⟩) =
      3*D + (P.table j (x j)).l := by
  rw [initial_head _ ch]
  cases h : x j <;> simp [price,port,offset,value] <;> omega

theorem agree_initial (ch : Channel P.scan j) (agree : ∀ k, Channel P.scan k → k ≠ j → x k = y k) :
    Board.AgreesOff ⟨_,single_edge ch⟩ (init P D x).h (init P D y).h := by
  intro f ne
  obtain ⟨⟨k,d⟩,ok⟩ := f
  simp only [EdgeAt,Allowed] at ok
  change decide (d < sel (start x) k) = decide (d < sel (start y) k)
  rw [left_sel P _ _ (by omega),left_sel P _ _ (by omega)]
  split
  · rfl
  by_cases same : k-1 = j
  · have neq : d ≠ -2 := by
      intro eq
      apply ne
      apply Subtype.ext; simp [eq]; omega
    have := ldepth_range (some (x (k-1)))
    have := ldepth_range (some (y (k-1)))
    simp only [decide_eq_decide]
    omega
  · rw [agree _ (by unfold Channel; omega) same]

theorem agree_budget (large : Large P D) (ch : Channel P.scan j)
    (agree : ∀ k, Channel P.scan k → k ≠ j → x k = y k) :
    ((init P D x).q:Int) + (P.table j (y j)).l =
      ((init P D y).q:Int) + (P.table j (x j)).l := by
  let f (z : Bits) := term P D 0 1 (fill z)
  have swaps (l : List Int) (nd : l.Nodup) (occ : j ∈ l)
      (good : ∀ k ∈ l, Channel P.scan k) :
      (l.map (f x)).sum + f y j = (l.map (f y)).sum + f x j := by
    let g (k : Int) := if k = j then f y k else f x k
    have eq : l.map g = l.map (f y) := by
      apply List.map_congr_left; intro k mem
      by_cases e : k = j
      · simp [g,e]
      · simp [g,e,f,left_value k _ _ _ (good k mem),agree k (good k mem) e]
    rw [←eq,show f y j = g j by simp [g]]
    exact swap_sum nd occ (by intro k ne; simp [g,ne])
  have t := swaps _ ((increasing P.length).imp (by intro a b h; omega))
    (mem_indices.mpr ch) (fun _ h => mem_indices.mp h)
  simp only [f,left_value _ _ _ _ ch] at t
  rw [init_q large,init_q large]
  simp only [cash,start,endpoint,outside,vertex,ite_true]
  omega

variable [Fintype (E P)]

theorem init_one (large : Large P D) (ch : Channel P.scan j)
    (agree : ∀ k, Channel P.scan k → k ≠ j → x k = y k) :
    (board P D large).total (init P D x) = (board P D large).total (init P D y) := by
  let e : E P := ⟨_,single_edge ch⟩
  apply ((board P D large).balance e (agree_initial ch agree)
    (init P D x).q (init P D y).q).mpr
  change _ + (price P D e ((init P D x).h e)).toNat =
    _ + (price P D e ((init P D y).h e)).toNat
  have := agree_budget large ch agree
  have := price_bound large e ((init P D x).h e)
  have := price_bound large e ((init P D y).h e)
  have := large.pos
  have hx : price P D e ((init P D x).h e) = _ := initial_price x ch
  have hy : price P D e ((init P D y).h e) = _ := initial_price y ch
  omega

theorem init_total (large : Large P D) (x y : Bits) :
    (board P D large).total (init P D x) = (board P D large).total (init P D y) := by
  suffices ∀ n : Nat, ∀ z : Bits, (∀ k, Channel P.scan k → (n:Int) < k → x k = z k) →
      (board P D large).total (init P D x) = (board P D large).total (init P D z) by
    apply this P.length y
    intro k hk ge; simp only [Channel,Program.scan] at hk; omega
  intro n
  induction n with
  | zero =>
    intro z agree
    apply init_one large (j := 1) (by have := P.scan.length; unfold Channel; omega)
    intro k ch _
    exact agree k ch (by have := ch.1; omega)
  | succ n ih =>
    intro z agree
    let j : Int := n+1
    by_cases ch : Channel P.scan j
    · let t : Bits := fun i => if i = j then x i else z i
      apply Eq.trans (ih t ?_) (init_one large ch ?_)
      · intro k hk ge
        by_cases eq : k = j
        · simp [t,eq]
        · simp [t,eq,agree k hk (by unfold j at eq; omega)]
      · intro k _ ne; simp [t,ne]
    · apply ih z
      intro k hk ge
      have ne : k ≠ j := by grind
      apply agree k hk
      unfold j at ne; omega

end Mobile.Physical
