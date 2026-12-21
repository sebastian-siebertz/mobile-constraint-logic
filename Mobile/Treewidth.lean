module
public import Mobile.Spine

/-! # Elimination width two for a polygon drawing

Use the elimination characterization of treewidth. A step makes all
remaining neighbours of the eliminated vertex pairwise adjacent, and
then deletes it. A suitable vertex exists in every nonempty noncrossing
drawing: take an interior vertex of a chord of shortest positive span,
measuring span by the number of skipped vertices in the linear order.
The new edges cannot cross anything after the deletion.
-/
@[expose] public section
noncomputable section
namespace Mobile
open Finset
open scoped Classical
variable {U : Type}

namespace Graph

/-- Fill the neighbourhood of x to a clique. In the elimination recursion
we look at this graph only on the remaining active vertices. -/
def fill (H : Graph U) (x : U) : Graph U where
  edge a b := H.edge a b ∨ (a ≠ b ∧ H.edge x a ∧ H.edge x b)
  symm := by
    rintro a b (e|⟨n,l,r⟩)
    · exact .inl (H.symm e)
    · exact .inr ⟨n.symm,r,l⟩
  loopless := by
    rintro a (e|⟨n,_,_⟩)
    · exact H.loopless a e
    · exact n rfl

inductive Eliminate (k : ℕ) : Graph U → Finset U → Prop
  | done (H) : Eliminate k H ∅
  | step {H : Graph U} {S : Finset U} (x : U) (hx : x ∈ S)
      (degree : ∃ f : {y // y ∈ S ∧ H.edge x y} → Fin k, Function.Injective f)
      (rest : Eliminate k (H.fill x) (S.erase x)) : Eliminate k H S

def TreewidthLE [Fintype U] (H : Graph U) (k : ℕ) : Prop := Eliminate k H univ

end Graph

namespace Drawing
variable (r : U → Point) (S : Finset U) (H : Graph U)

def Nested : Prop :=
  ∀ ⦃a b c d⦄, a ∈ S → b ∈ S → c ∈ S → d ∈ S → H.edge a b → H.edge c d →
    ¬ (r a < r c ∧ r c < r b ∧ r b < r d)

def skipped (a b : U) := S.filter fun c =>
  (r a < r c ∧ r c < r b) ∨ (r b < r c ∧ r c < r a)

def Ear (x : U) := ∀ y ∈ S, H.edge x y → ∀ z, z ∉ skipped r S x y

variable {r S H} {a b c d x y z : U}

theorem skipped_subset (h : Nested r S H) (ha : a ∈ S) (hb : b ∈ S)
    (e : H.edge a b) (hx : x ∈ skipped r S a b) (hy : y ∈ S) (f : H.edge x y) :
    skipped r S x y ⊂ skipped r S a b := by
  obtain ⟨xs,inside⟩ := mem_filter.mp hx
  have ac := h ha hb xs hy e f
  have ca := h hy xs ha hb (H.symm f) e
  have bc := h hb ha xs hy (H.symm e) f
  have cb := h hy xs hb ha (H.symm f) (H.symm e)
  constructor
  · intro z hz
    obtain ⟨zs,iz⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨zs,by grind⟩
  · intro sub
    have := (mem_filter.mp (sub hx)).2
    grind

theorem find_ear (h : Nested r S H) (ne : S.Nonempty) : ∃ x ∈ S, Ear r S H x := by
  let chord (n : ℕ) := ∃ a ∈ S, ∃ b ∈ S, H.edge a b ∧
    0 < (skipped r S a b).card ∧ (skipped r S a b).card = n
  by_cases has : ∃ n, chord n
  · obtain ⟨a,ha,b,hb,e,pos,eq⟩ := Nat.find_spec has
    obtain ⟨x,hx⟩ := card_pos.mp pos
    refine ⟨x,(mem_filter.mp hx).1,?_⟩
    intro y hy f z hz
    have lt := card_lt_card (skipped_subset h ha hb e hx hy f)
    have le := Nat.find_min' has (show chord (skipped r S x y).card from
      ⟨x,(mem_filter.mp hx).1,y,hy,f,card_pos.mpr ⟨z,hz⟩,rfl⟩)
    omega
  · obtain ⟨x,hx⟩ := ne
    exact ⟨x,hx,fun y hy e z hz => has ⟨_,x,hx,y,hy,e,card_pos.mpr ⟨z,hz⟩,rfl⟩⟩

theorem Ear.degree (ear : Ear r S H x) (inj : Function.Injective r) :
    ∃ f : {y // y ∈ S ∧ H.edge x y} → Fin 2, Function.Injective f := by
  refine ⟨fun y => if r y.val < r x then 0 else 1,?_⟩
  rintro ⟨a,ha,e⟩ ⟨b,hb,f⟩ eq
  have ab := ear a ha e b
  have ba := ear b hb f a
  have na : r x ≠ r a := fun h => H.loopless x (inj h ▸ e)
  have nb : r x ≠ r b := fun h => H.loopless x (inj h ▸ f)
  simp only [skipped,mem_filter,ha,hb,true_and] at ab ba
  apply Subtype.ext
  apply inj
  simp only at eq ⊢
  split_ifs at eq <;> first | contradiction | grind

theorem Ear.no_skip (ear : Ear r S H x) (ha : a ∈ S) (hb : b ∈ S)
    (e : H.edge x a) (f : H.edge x b) (hc : c ∈ S.erase x)
    (inj : Function.Injective r) : ¬ (r a < r c ∧ r c < r b) := by
  obtain ⟨n,hc⟩ := mem_erase.mp hc
  have ne : r c ≠ r x := fun h => n (inj h)
  have u := ear a ha e c
  have v := ear b hb f c
  simp only [skipped,mem_filter,hc,true_and] at u v
  grind

theorem Ear.fill (ear : Ear r S H x) (inj : Function.Injective r)
    (h : Nested r S H) : Nested r (S.erase x) (H.fill x) := by
  intro a b c d ha hb hc hd e f alt
  have a' := (mem_erase.mp ha).2
  have b' := (mem_erase.mp hb).2
  have c' := (mem_erase.mp hc).2
  have d' := (mem_erase.mp hd).2
  rcases e with e | ⟨_,e₁,e₂⟩
  · rcases f with f | ⟨_,f₁,f₂⟩
    · exact h a' b' c' d' e f alt
    · exact ear.no_skip c' d' f₁ f₂ hb inj alt.2
  · exact ear.no_skip a' b' e₁ e₂ hc inj ⟨alt.1,alt.2.1⟩

theorem eliminate (h : Nested r S H) (inj : Function.Injective r) : Graph.Eliminate 2 H S := by
  induction S using Finset.strongInductionOn generalizing H with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · exact .done H
    obtain ⟨x,hx,ear⟩ := find_ear h ne
    exact .step x hx (ear.degree inj) (ih _ (erase_ssubset hx) (ear.fill inj h))

theorem treewidth_two [Fintype U] (d : Drawing H.edge) : H.TreewidthLE 2 :=
  eliminate (r := d.loc) (fun _ _ _ _ _ _ _ _ => d.planar) d.unique

end Drawing
end Mobile
