# Proof map

Section numbers and comparisons here refer to the [original paper at v1.0.0](https://github.com/sebastian-siebertz/mobile-constraint-logic/blob/v1.0.0/paper/mobile-constraint-logic.pdf). The [revised paper](paper/mobile-constraint-logic.pdf) changes the score test, switch costs, interlock and proof of the converse simulation. Those changes are outside this formalization.

 All names below are in the Mobile namespace. Start with [Main](Mobile/Main.lean) for the concrete graph and [Completeness](Mobile/Completeness.lean) for the complexity conclusions. The source of each theorem gives its exact hypotheses.

## Mobile constraint logic and search

| Section | Lean source | Checked statement |
| --- | --- | --- |
| 2 | [Model](Mobile/Model.lean) | Board.Step uses an endpoint bit per edge. Board.reversible, Board.conservation, Board.balance and Board.payment verify the refund and conservation identities. |
| 2 and 4.6 | [Search](Mobile/Search.lean) | mcl_bound gives a witness shorter than the number of vertices times two to the number of weighted edges. sliding_bound gives a witness shorter than two to the number of vertices. Both follow by reusing short routes to repeated codes. [Space](Mobile/Space.lean) splits witnesses at their midpoint and proves a bound on the search stack. |

The board allows arbitrary endpoint maps. It includes the simple graphs of the paper. Graph.Placement uses a zero-or-one occupancy function and an independence proof. Graph.Along checks adjacency and the change at every vertex.

## Words, tests and walks

| Section | Lean source | Checked statement |
| --- | --- | --- |
| 3.1 | [Words](Mobile/Words.lean) | common_copy characterizes words differing in at most one position. word_iff_rows proves both directions of the two-row reduction. |
| 3.2 | [Scan](Mobile/Scan.lean) | binary_scan and flat_scan prove the recognition criterion, including the boundary sum, the slack bound and the reverse direction. |
| 3.2 | [Layout](Mobile/Layout.lean), [Realize](Mobile/Realize.lean) | The layout uses a forced zero for a forbidden record and extra dummies for parity. labels_length and labels_small give explicit bounds. word_iff_scan_moves realizes words and copies independently, with crossings tested against the actual flattened label list. |
| 3.3–3.5 | [Zigzag](Mobile/Zigzag.lean), [Edits](Mobile/Edits.lean) | zigzag_scan proves both directions for the external-selection system. A failed entrance test defines a cut. Dirty states at an interior marker cannot help a walk. whole_row_scan also handles a row rewritten all at once. |
| 3.3–3.5 | [Score](Mobile/Score.lean), [Encoding](Mobile/Encoding.lean) | success_iff identifies list scores with indexed scores. Program.pass_iff_cross handles a matching choice of labels. Encoding.word_iff_zigzag composes the arguments under a static array encoding. |
| 3.3 | [Bandwidth](Mobile/Bandwidth.lean), [ZigzagOuter](Mobile/ZigzagOuter.lean) | bandwidth_six, outerplane and weighted_paths certify the order, boundary edges and path components for any list of binary and forced channels. |
| 3.6 | [Subdivision](Mobile/Subdivision.lean), [SmallWidth](Mobile/SmallWidth.lean) | Both traversals, pendant budgets and cancellation of excursions are proved on paths. pathwidth_four constructs a decomposition for finite graphs labeled in the subdivision strip. |

## From walks to independent sets

| Section | Lean source | Checked statement |
| --- | --- | --- |
| 4.1 | [Path](Mobile/Path.lean) | induced_path implements rearrangement by slides. transfer handles any feasible redistribution of deficit on joined paths with fixed exterior. |
| 4.2 and 4.6 | [Interlock](Mobile/Interlock.lean) | Legal placements on the three banks obey the blocking rule. fixedHead, output and arbitrarySlides control all reachable positive loads. Full and neutral patterns and both loading schedules are constructed. |
| 4.6 | [Routes](Mobile/Routes.lean), [Loading](Mobile/Loading.lean) | redistribute realizes the W and Z rearrangements. loadingX and loadingY also realize private-path supply. LocalMove.concrete checks the one-edge change. Execute.reverse unloads. |
| 4.3 | [Scale](Mobile/Scale.lean) | The offset dominates the conserved value and all costs. The two capacity orders satisfy the ratio bound. local_loading specializes the loading proofs. |
| 4.4–4.5 | [Recovery](Mobile/Recovery.lean), [Simulation](Mobile/Simulation.lean) | Board.recover reconstructs a walk from projected slides. An invariant tracks a majority component or a pending traversal. The simulation verifies the reverse direction using local reachability routines. |
| 4.4–4.6 | [Assembly](Mobile/Assembly.lean) | Assembly.simulation derives the projected slide restrictions from the bank lemmas under local graph and accounting hypotheses. It uses Assembly.Routines for the intended transfers. |
| 4.6 | [Outer](Mobile/Outer.lean) | The cyclic order of the interlock is bijective, has the stated size, and has no alternating edge endpoints. The port edge is on the boundary. |
| 4.7 | [Width](Mobile/Width.lean), [Decomposition](Mobile/Decomposition.lean) | Six simultaneous slots suffice for the strip with interlocks and private paths. pathwidth_five samples a finite total preorder of bags. Tied indices give equal bags by convexity. |

## Instantiating the reductions

The interface theorem `Mobile.word_iff_slides` in [Reduction](Mobile/Reduction.lean) separates the steps of the proof. The concrete theorem is `Mobile.Input.word_iff_slides` in [Main](Mobile/Main.lean). Its only inputs are the word instance, a decision procedure for the alphabet relation and positivity of the alphabet size.

| Section | Lean source | Checked statement |
| --- | --- | --- |
| 3.1–3.2 | [CompileBits](Mobile/CompileBits.lean), [CompileTable](Mobile/CompileTable.lean), [Compile](Mobile/Compile.lean) | The channel numbering, inverse indexing, padding, table lookup and label formulas give an instance of Encoding. |
| 3.3–3.5 | [BoardBase](Mobile/BoardBase.lean), [BoardSelect](Mobile/BoardSelect.lean), [BoardBudget](Mobile/BoardBudget.lean) | Signed depth and a centre index specify each vertex. The proof relates availability to selected vertices and verifies the price and cash bounds. |
| 3.3–3.5 | [BoardLinks](Mobile/BoardLinks.lean), [BoardOrdinary](Mobile/BoardOrdinary.lean), [BoardWeight](Mobile/BoardWeight.lean), [BoardSteps](Mobile/BoardSteps.lean), [BoardBack](Mobile/BoardBack.lean) | The two directions of the step correspondence cover both kinds of edge. |
| 3.5 | [BoardCoordinates](Mobile/BoardCoordinates.lean), [BoardTotal](Mobile/BoardTotal.lean) | The start and finish are represented exactly. The left-end configurations have the same conserved value even without a walk. |
| 3.3 | [BoardGeometry](Mobile/BoardGeometry.lean), [Restrictions](Mobile/Restrictions.lean) | An order of bandwidth six and an outerplane order apply to the actual compiled board. Weighted edges form paths. Ordinary edges are loopless and disjoint from weighted edges. |
| 3.6 | [Pendant](Mobile/Pendant.lean), [BoardExpand](Mobile/BoardExpand.lean), [BoardLine](Mobile/BoardLine.lean), [BoardLift](Mobile/BoardLift.lean), [BoardReturn](Mobile/BoardReturn.lean), [BoardSplice](Mobile/BoardSplice.lean) | The leaf construction and simultaneous subdivision preserve reachability in both directions. The projection accounts for partial traversals and visits to a shared port. |
| 3.6 | [BoardBalance](Mobile/BoardBalance.lean), [SmallStrip](Mobile/SmallStrip.lean), [Boundary](Mobile/Boundary.lean), [SmallOuter](Mobile/SmallOuter.lean), [SmallResult](Mobile/SmallResult.lean) | The two unit-budget endpoints, edge costs, finite cardinalities, boundary order and width-four decomposition are proved together. In the new order all weighted edges join consecutive positions. |
| 4.3–4.6 | [Graph](Mobile/Graph.lean), [GraphAssembly](Mobile/GraphAssembly.lean), [GraphStandard](Mobile/GraphStandard.lean), [GraphSize](Mobile/GraphSize.lean) | Each vertex of the finite graph belongs to exactly one path or interlock interior. The embedding identifies shared ports. The proofs derive the accounting and projection laws for arbitrary slides. |
| 4.3–4.6 | [RoutineBase](Mobile/RoutineBase.lean), [RoutineLoad](Mobile/RoutineLoad.lean), [RoutinePath](Mobile/RoutinePath.lean), [Routines](Mobile/Routines.lean) | Local moves lift to legal global slides. The equivalence and equal-size theorem apply to every finite board with distinct ends and admissible endpoints of the same total. [Instances](Mobile/Instances.lean) sends unequal totals to the two isolated vertices of a fixed negative instance. |
| 4.3 and 4.7 | [Spine](Mobile/Spine.lean), [Glue](Mobile/Glue.lean), [Contract](Mobile/Contract.lean), [BoundaryWalk](Mobile/BoundaryWalk.lean) | The proof inserts interlocks in boundary gaps, accounts for private paths and contracts connected groups of corners. The general construction covers shared endpoints, bridges and the closing edge of a boundary cycle. |
| 4.7 | [Strip](Mobile/Strip.lean), [Treewidth](Mobile/Treewidth.lean) | The finite sliding graph embeds in the six-slot strip. An elimination proof removes ears from any noncrossing drawing, keeping at most two later neighbours. |

## Algorithms and resource bounds

* [CompileBoard](Mobile/CompileBoard.lean) and [CompileSize](Mobile/CompileSize.lean) give explicit bounds on the address rectangle, fees, budgets, scale and number of vertices.
* [CompileEdges](Mobile/CompileEdges.lean), [CompileOutput](Mobile/CompileOutput.lean) and [CompileTime](Mobile/CompileTime.lean) verify membership in the output lists, including both independent sets. Repeated names in a list denote the same vertex. An unordered pair can be listed in either direction. Failed edge candidates are charged. [Cached](Mobile/Cached.lean) proves equality of the array implementation and the output of the charged generator.
* [SmallEmit](Mobile/SmallEmit.lean) and [CompileMCL](Mobile/CompileMCL.lean) handle both MCL outputs. [GeneralSize](Mobile/GeneralSize.lean) covers the separate unary simulation. These algorithms count visits to lists and operations on prepared tables. The degree proofs use the inductive predicate `Time.Poly` for polynomials with nonnegative integer coefficients.
* [Decision](Mobile/Decision.lean) implements the two Boolean decision procedures. [Space](Mobile/Space.lean) proves the divide-and-conquer recurrence and [Memory](Mobile/Memory.lean) bounds the registers and stack. The width parameter for MCL is the number of vertices plus twice the number of weighted edges plus the maximum input number width in bits. For sliding it is the vertex count. The bound is `12*(n+1) + n*(3*n+1)` in this model.
* [Hardness](Mobile/Hardness.lean) proves polynomial composition and the exact target promises. [Completeness](Mobile/Completeness.lean) pairs the hardness transfer with membership. The guards in [Smoke.lean](Smoke.lean) exercise both decision procedures and the word compiler.

## External input and conventions

[Wrochna, Theorem 3](https://arxiv.org/abs/1405.0847) supplies a fixed alphabet and digraph and a polynomial-time reduction from each PSPACE language to valid equal-length words. The theorem `Complexity.complete` is parameterized by the source class and the predicate certifying this external first stage. It preserves the given certificate. The project does not define PSPACE via a concrete Turing-machine library. The resource accounting and Boolean correctness proofs are about the specified list and register algorithms. In particular, the stack proof concerns depth-first evaluation, independent of how Lean compiles a recursive function. The midpoint proof gives deterministic search directly.

The graph conventions are combinatorial. An outerplane certificate uses a noncrossing cyclic order. For the general input, visits to a vertex may be represented by separate corners. The input certificate records their connections. The equivalence to a topological drawing, the elimination characterization of treewidth, and the standard machine interpretation of the cost models are external conventions. The linear-time tree algorithm cited for background is unused by the reductions.

The implementation makes three choices worth comparing with the manuscript.

1. Every channel uses the binary shape. Constant tests use two equal labels, so the extra bit cannot affect a score.
2. The normalized depth order determines the first port of each interlock. The width proof adjusts the local clock and slots for the left arm to match that orientation.
3. Before subdivision each added budget path is represented by one weighted edge of costs one and Q. Subdivision gives the intended Q minus one edges.

Lean checks the definitions and proofs in this repository. Checking that a mathematical definition captures the intended prose remains a human review task.
