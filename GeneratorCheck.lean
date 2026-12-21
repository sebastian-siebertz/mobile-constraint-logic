import Mobile

/-! Run the full cached generator for an empty word over one symbol.
The lengths count records, including repeated names. -/
open Mobile
private def loops : Words.Digraph := fun a b => a = b
private instance : DecidableRel loops := fun a b => inferInstanceAs (Decidable (a = b))
private def sample : Input loops 1 := ⟨[],[],trivial,trivial,rfl⟩

private def counts : Nat × Nat × Nat × Nat :=
  let l := sample.fast (by decide)
  (l.nodes.length,l.edges.length,l.source.length,l.goal.length)

#guard counts == (523416,823026,235655,235655)
