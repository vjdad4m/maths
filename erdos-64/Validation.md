# Validation record for Erdős #64

## Scope

The search input in [Labelled.lean](Labelled.lean) is a family of symmetric zero-diagonal Boolean matrices. Vertices 0 and 1 have degree two, all other vertices have degree three, and every nontrivial cut has an edge. The conclusion is an ordinary simple cycle of length 4, 8 or 16. Relabelling lets the C++ search discover the second defect at any position.

The independent search, the small SAT checks and the conditional Lean proofs have separate entry points. A run producing no output, a timeout or an interrupted log supplies no exclusion.

## Supplied evidence and reproduction

The input archive was `Erdos64.zip`, SHA-256 `8cd0a57bb0069a5d2d18c5f9bc2140a5504ae4a461746a6b64b4b4fcb7b198e1`. It was kept outside this package. All 12 inputs in the test directory agreed byte-for-byte with the archive after the test. Running `OMP_NUM_THREADS=4 sh reproduce.sh` in that directory produced three new logs matching the original logs after removing elapsed times.

| Traversal | Forbid | Last order | Completed branches at that order | Search states reported |
|---|---|---:|---:|---:|
| Supplied edge traversal | 4, 8, 16 | 30 | 0 | 92,380,847 |
| Supplied path traversal | 4, 8, 16 | 32 | 0 | 286,195,241 |
| Independent induced-prefix traversal | 4, 8, 16 | 32 | 0 | 589,277,082 |
| Supplied path traversal | 4, 8 | 24 | 27,459 | 36,964,634 |
| Independent induced-prefix traversal | 4, 8 | 24 | 16,177 | 52,606,411 |
| Independent induced-prefix traversal | 4, 8, 16 | 34 | 0 | 1,868,701,926 |
| Widened supplied path traversal | 4, 8, 16 | 34 | 0 | 878,338,541 |

The two supplied traversals freeze old vertices in discovery order. One checks paths towards a prospective endpoint, the other collects all forbidden endpoints. Their common generation rule means their agreement alone cannot check its completeness. The induced-prefix traversal chooses all older neighbours simultaneously for each new vertex. Its different symmetry rules change the number of branches in positive controls. The independent traversal through 32 was run twice, including via `./replay.sh 32`. Both outputs matched [results-32.txt](results-32.txt). The [through-34 run](results-34.txt) used the same source and `OMP_NUM_THREADS=8 ./replay.sh 34`, with 1,217 jobs and all 16 even orders present. A separate test under undefined-behaviour sanitization checked 128 path decisions, combining lengths 1 through 32 with caps 0, 4, 8 and 16.

For a second traversal through 34, we widened a separate copy of the supplied `path_search.cpp` (original SHA-256 `b21056f9af8170ccc7508bcbe5de990c33b67ca5520da1792086a046e9c930d1`). We changed the vertex mask to `uint64_t`, used `__builtin_ctzll` and `__builtin_popcountll`, expanded the neighbour and hit arrays to 34 and 35 entries respectively, and raised the argument limit to 34. The search rules were unchanged. The widened copy reproduced all rows and the step count of the 24-vertex control. Built with `g++ -O3 -march=native -std=c++17 -fopenmp` and run with eight threads and arguments `34 16`, it returned zero for every even order from 4 through 34. This cross-check still relies on compiled code.

With both symmetry rules disabled, `induced 24 16 --plain` reached 45,290,740 states with zero completions. The relaxed `induced 20 8 --plain` control gave 336 completions. These counts exercise the unpruned mode independently of the two sibling-ordering rules.

## Direct SAT control through order 10

Run the following with CaDiCaL on PATH, or set `--solver` to its path. We used CaDiCaL 2.1.3. The optional `--save` argument creates a fresh directory for the DIMACS inputs and ASCII LRAT proofs.

```sh
python3 check_sat.py --solver cadical --save /tmp/erdos64-sat-example
python3 check_sat.py --verify /tmp/erdos64-sat-example
```

[The script](check_sat.py) creates a variable for each unordered vertex pair. For each row of target degree $d$, every set of $d+1$ incident variables must contain a false literal and every set of $n-d$ incident variables must contain a true one. Each potential simple 4- or 8-cycle contributes one all-negative clause. Smallest label first and the order of its two adjacent labels remove duplicate orientations. There are no graph symmetry constraints or connectivity requirements in these formulas. Unsatisfiability covers disconnected graphs too.

For each added proof clause, the checker sets all its literals to false and processes the indicated premises in order. Each must be unit under the current assignment until one is contradictory. Retaining deleted premises is sound for these reverse unit propagation proofs. The checker rejects missing justifications and RAT steps and requires a derived empty clause.

| Order | Original clauses | Checked additions | Result |
|---:|---:|---:|---|
| 4 | 17 | 3 | UNSAT |
| 6 | 135 | 28 | UNSAT |
| 8 | 3,150 | 2,203 | UNSAT |
| 10 | 115,512 | 283,994 | UNSAT |

The second command replays existing proofs against freshly generated clauses, without invoking CaDiCaL. It matched every count. Proof sizes can vary with solver version. Tests with invalid proof fragments also rejected a non-unit step, a negative hint, a reused ID and a proof with no empty clause.

At order 32 the direct encoding alone would list $32!/(24!\,16)=26{,}506{,}116{,}000$ distinct 8-cycles and $32!/(16!\,32)=393{,}008{,}709{,}555{,}221{,}760{,}000$ distinct 16-cycles. The larger orders therefore use the induced-prefix search. A compact SAT encoding or a certified proof of completeness for that implementation would further reduce the trust needed.

## Lean audit

`./check-lean.sh` checks the Lean and Mathlib pins, builds in a fresh temporary directory, runs sequentially with asynchronous elaboration disabled and treats warnings as errors. [The axiom log](Axioms.log) records the result. Its 55 reports use only the standard Lean principles `propext`, `Classical.choice` and `Quot.sound`, sometimes a subset. The finite hypotheses remain explicit in the theorem types and therefore do not appear in `#print axioms`.

The first proof route uses separate exclusions for total deficits zero and two. The radius-one argument and the connected and labelled corollaries need only the latter input. The SAT checks through 10 do not establish the larger exclusions.

### Proof trees and residual assumptions

The same command checks [Prefix.lean](Prefix.lean) and [Replay.lean](Replay.lean). The chain of implications is

```text
check = true  →  Refuted  →  no completion of that prefix
singleton-root proofs at each even order through N  →  LabelledSearch N
```

The first implication is `Replay.check_sound`. The second is `Refuted.sound`, proved by induction over the tree. The last implication is `certificates_labelled`. It starts the root at label 0 and uses the other prescribed defect at label 1 for the initial completion. Later swaps can move the unresolved defect.

* `Fits.capacity` bounds the number of open vertices plus the number with two slots by three times the unseen order plus the unused defect allowance.
* `Fits.unblocked` handles ordinary paths of lengths 2, 6 and 14. Only a simple path with both ends among the proposed parents can supply this reason for rejecting a branch.
* `Fits.pair` retains a completion in which the second child's score is at most the first child's. It removes the first child from the second parent set before scoring, so an edge between the children is allowed. For the search ordering, remove the active vertex and score the remaining set by one plus its maximum label, or zero if empty.
* `Refuted.twins` transfers an entire child proof when swapping two old non-root vertices with equal rows and columns, provided neither has retired as the second defect. This requires a proof for the swapped state. It does not establish that the optimized iterator always kept the right representative when combining the two symmetry rules.

The Boolean checker branches over all parent subsets without symmetry pruning. It tests paths of lengths 2 and 6. It omits the 14-edge test, so it can leave additional branches unresolved. It rejects on fuel exhaustion and on a saturated full state with both defects assigned. Kernel tests exercise those two failures and both path tests, including a six-edge walk with repeated vertices that must fail the simple-path test.

At orders 4 and 6, Lean normalizes the entire Boolean search with `decide +kernel`. A monolithic reduction of the order-8 tree exceeded a 6,500,000 KiB virtual memory limit. The following replay uses separate proofs of the individual nodes.

### Split replay

[The generator](split_proof.py) emits a Lean state definition and a theorem for every visited node. A leaf checks the capacity or sealed-frontier rule. A branch checks its candidate frontier against the actual open vertices, the active and fresh labels, all compulsory child proofs and the separate retirement obligation. Each verification refers to its immediate children. No theorem reduces an entire large subtree.

The central coverage step in [Split.lean](Split.lean) is `State.branch`. For any eligible parent set, remove duplicate entries in the supplied frontier list and filter the resulting list by membership in the set. Lean proves this produces a sublist of length at most three whose associated set is exactly the required parent set. The checker visits every such sublist containing the active vertex. Each one needs either a child proof, a common neighbour or a verified six-edge path. The path checker tests endpoints, old-vertex membership, adjacency and distinctness. It does not need to trust the Python generator's search for witnesses.

| Order | Node proofs | Branches | Leaves | New-vertex steps | Retirements |
|---:|---:|---:|---:|---:|---:|
| 8 | 212 | 106 | 106 | 179 | 32 |
| 10 | 923 | 502 | 421 | 808 | 114 |
| 12 | 3,649 | 1,975 | 1,674 | 3,294 | 354 |
| 14 | 6,743 | 3,731 | 3,012 | 6,259 | 483 |

[Orders.lean](Orders.lean) checks that the root certificate rejects a missing child, an incorrect frontier and a reused fresh label. It also tests simple paths, including rejection of a repeated vertex or a nonexistent edge. As a separate negative control, changing the last vertex of a generated path from 6 to 3 in the order-8 certificate caused Lean to reject the branch at node 15.

To inspect the generated terms, run `python3 split_proof.py 8` or `python3 split_proof.py 10`. The entry point compiles the emitted modules in a temporary directory, imports their root theorems, and checks the combined result. The Lean kernel checks the resulting proof terms. Their conclusions do not rely on the generator's correctness, the branch counts or the external SAT certificates. The C++ symmetry rules, parallel job queue and large zero counts still have no proved correspondence to a complete family of refutations.

### Extended replay through 12

The `--through12` option also runs [split_twelve.py](split_twelve.py). This uses the same generator, shares the 3,649 state definitions, and cuts the proof after six transitions. The 50 resulting subtrees are grouped into seven modules with 521, 516, 521, 513, 520, 514 and 519 nodes. The upper 25 nodes use the checked subtree theorems to close the root. The grouping does not affect the mathematical coverage argument.

[Twelve.lean](Twelve.lean) assembles the unconditional theorem `Erdos64.Prefix.Split.labelled_twelve : LabelledSearch 12`. The [four additional axiom reports](Axioms12.log) include the 56-vertex consequence for the cubic bipartite case.

### Extended replay through 14

With `--through14`, [split_proof.py](split_proof.py) chooses a frontier vertex minimizing the number of compatible co-parents, breaking ties by the number of open slots and then by label. The score determines which vertex to consider. The kernel still checks coverage at that vertex. A cut at depth eight leaves 135 upper nodes and 153 subtrees. Their seven modules contain 943, 944, 944, 943, 944, 943 and 947 nodes. Only states through the cut are shared.

[Fourteen.lean](Fourteen.lean) assembles `Erdos64.Prefix.Split.labelled_fourteen : LabelledSearch 14`. The [five additional axiom reports](Axioms14.log) include the 62-vertex theorem and its equality case. Stopping at this stage leaves ten even orders from 16 through 34.

### Compact replay through 16

The `--through16` mode uses two additional proof rules from order 8 onward.

* [Conflict.lean](Conflict.lean) checks a proposed subset of the frontier. For every distinct pair in the subset, Lean checks an existing path of length two or six. No unseen vertex may be adjacent to two members, since those two edges would close a 4- or 8-cycle. Every open member needs at least one unseen neighbour, and a member with two slots needs a second. Only the unused retirement can reduce this sum by one. The inequality is `Fits.incompatible` in [Prefix.lean](Prefix.lean).
* [Transfer.lean](Transfer.lean) reuses the theorem for a previously closed state. The generator proposes a permutation and an inverse. Lean verifies the left inverse on the whole finite type, preservation of the old set, fixation of the root and any retired defect, and equality of all old adjacency entries after the permutation. Injectivity on a finite type of the same size gives bijectivity. The proof uses `Refuted.transfer` and requires no theorem about the generator's method of finding similar states.

[Controls.lean](Controls.lean) checks both rules on two seven-vertex prefixes of an order-8 problem. A verified six-edge path rules out filling both remaining slots with one new vertex. A permutation swapping vertices 4 and 5 transports that result. The tests reject missing or non-simple path witnesses, insufficient slot counts, an incorrect inverse, incorrect adjacency and a noninjective map.

| Order | Node proofs | Branches | Ordinary leaves | Incompatible sets | Transfers |
|---:|---:|---:|---:|---:|---:|
| 8 | 85 | 38 | 15 | 19 | 13 |
| 10 | 201 | 99 | 7 | 68 | 27 |
| 12 | 614 | 276 | 22 | 206 | 110 |
| 14 | 2,101 | 1,003 | 205 | 745 | 148 |
| 16 | 7,779 | 3,465 | 1,032 | 2,565 | 717 |

For orders 12, 14 and 16, [split_dag.py](split_dag.py) checks dependencies by grouping proofs in decreasing depth. Each growth or retirement adds one to the depth. Transfers keep depth fixed, so the proof for a source and its transfers go into the same module, in that order. At order 16 there are 120 nodes above depth eight. The other 7,659 nodes include 708 transfers. The modules on each level can be checked in parallel once all deeper levels are complete. To inspect these files, create an empty directory and run `python3 split_dag.py DIRECTORY 16 7`. For smaller examples use `python3 split_proof.py 8 --compact`.

[Sixteen.lean](Sixteen.lean) assembles `Erdos64.Prefix.Split.labelled_sixteen : LabelledSearch 16` and `bipartite_72` without any finite hypotheses. Only the 4- and 8-cycle filters are needed in these certificates, even at order 16. The script prints [seven more axiom reports](Axioms16.log), giving 71 in total. The theorem `above_sixteen_bipartite_144` still takes the nine even root proofs from 18 through 34 as input. The external searches do not discharge that premise in Lean.
