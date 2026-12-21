module
public import Mobile.Spine

/-! # Contracting connected sets in a polygon

Disjoint walks cannot have alternating endpoints. Indeed, some edge of
the second walk separates the endpoints of the first walk and would
therefore cross an edge of the first walk. This lets us collapse each
vertex of a polygonal graph to a chosen representative of its fibre.
-/
@[expose] public section
noncomputable section
namespace Mobile.Drawing
open Relation
variable {U V : Type} {H : Graph U} {G : Graph V}

def Within (H : Graph U) (S : U → Prop) (p q : U) :=
  H.edge p q ∧ S p ∧ S q

abbrev Route (H : Graph U) (S : U → Prop) := ReflTransGen (Within H S)

variable {S T : U → Prop} {a b x y : U}

theorem reverse (w : Route H S x y) : Route H S y x := by
  induction w with
  | refl => exact .refl
  | tail _ e ih => exact ih.head ⟨H.symm e.1,e.2.2,e.2.1⟩

theorem exit (w : Route H S x y) (inside : U → Prop) (hx : inside x) (hy : ¬ inside y) :
    ∃ p q, H.edge p q ∧ S p ∧ S q ∧ inside p ∧ ¬ inside q := by
  induction w with
  | refl => contradiction
  | @tail z _ _ e ih =>
    by_cases h : inside z
    · exact ⟨_,_,e.1,e.2.1,e.2.2,h,hy⟩
    · exact ih h

variable (d : Drawing H.edge)

def inside (a b x : U) := d.loc a < d.loc x ∧ d.loc x < d.loc b

theorem outside (p : S x) (na : ¬ S a) (nb : ¬ S b) (h : ¬ inside d a b x) :
    d.loc x < d.loc a ∨ d.loc b < d.loc x := by
  rcases lt_or_ge (d.loc x) (d.loc a) with e|e
  · exact .inl e
  have n : d.loc a ≠ d.loc x := fun q => na (d.unique q ▸ p)
  have f : d.loc b ≠ d.loc x := fun q => nb (d.unique q ▸ p)
  exact .inr (lt_of_le_of_ne (le_of_not_gt (fun k => h ⟨lt_of_le_of_ne e n,k⟩)) f)

theorem no_pass (w : Route H S x y) (e : H.edge a b) (na : ¬ S a) (nb : ¬ S b)
    (hx : inside d a b x) (hy : ¬ inside d a b y) : False := by
  obtain ⟨p,q,f,_,sq,hp,hq⟩ := exit w _ hx hy
  rcases outside d sq na nb hq with l|r
  · exact d.planar (H.symm f) e ⟨l,hp.1,hp.2⟩
  · exact d.planar e f ⟨hp.1,hp.2,r⟩

theorem disjoint (w : Route H S a b) (v : Route H T x y)
    (sa : S a) (sb : S b) (dis : ∀ i, S i → T i → False) :
    ¬ (d.loc a < d.loc x ∧ d.loc x < d.loc b ∧ d.loc b < d.loc y) := by
  rintro ⟨ax,xb,by'⟩
  obtain ⟨p,q,f,tp,tq,hp,hq⟩ := exit v (inside d a b) ⟨ax,xb⟩ (fun k => lt_asymm by' k.2)
  have np : ¬ S p := fun s => dis p s tp
  have nq : ¬ S q := fun s => dis q s tq
  rcases outside d tq (dis a sa) (dis b sb) hq with l|r
  · exact no_pass d w (H.symm f) nq np ⟨l,hp.1⟩ (fun h => lt_asymm hp.2 h.2)
  · exact no_pass d (reverse w) f np nq ⟨hp.2,r⟩ (fun h => lt_asymm hp.1 h.1)

/-- For each edge it suffices to find a walk between representatives
using only the two corresponding fibres. Unused vertices are harmless. -/
def contract (π : U → V) (rep : V → U) (sec : ∀ x, π (rep x) = x)
    (lift : ∀ {i j}, G.edge i j → Route H (fun x => π x = i ∨ π x = j) (rep i) (rep j)) :
    Drawing G.edge where
  loc x := d.loc (rep x)
  unique := by
    intro x y h
    simpa only [sec] using congrArg π (d.unique h)
  planar := by
    intro i j k l e f alt
    apply disjoint d (lift e) (lift f) (.inl (sec i)) (.inr (sec j)) _ alt
    rintro x (rfl|rfl) (eq|eq) <;> subst_vars
    · exact lt_irrefl _ alt.1
    · exact lt_irrefl _ (lt_trans alt.1 (lt_trans alt.2.1 alt.2.2))
    · exact lt_irrefl _ alt.2.1
    · exact lt_irrefl _ alt.2.2

end Mobile.Drawing
