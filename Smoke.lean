import Mobile

open Mobile Mobile.Examples Mobile.Space

#guard Token.decideReach segment vertices (endpoint false) (endpoint true)
#guard !Token.decideReach Sliding.pair vertices (Sliding.atSide false) (Sliding.atSide true)
#guard Logic.check single start goal
#guard !Logic.check single start ⟨goal.h,goal.v,5⟩
#guard Logic.decideReach tiny vertices emptyEdges 1 (isolated true) (isolated true)
#guard !Logic.decideReach tiny vertices emptyEdges 1 (isolated false) (isolated true)

private def arcs : Words.Digraph := fun a b => a = b
private instance : DecidableRel arcs := fun i j => inferInstanceAs (Decidable (i = j))

private def emptyWord : Input arcs 1 := ⟨[],[],trivial,trivial,rfl⟩
private def singleton : Input arcs 1 :=
  ⟨[0],[0],by simp [Words.Valid],by simp [Words.Valid],rfl⟩

#guard (emptyWord.original (by decide)).nodes.length > 0
#guard (singleton.original (by decide)).source = (singleton.original (by decide)).target
#guard (emptyWord.binary (by decide)).source.2 = 1
#guard emptyWord.capacity > 0
