# The cardinality-weighted union-closed inequality on at most eight points

**Lean entry point:** `CardinalityEightComplete.lean`, theorem
`UnionClosedBoundary.cardinalityWeighted_eight`.

Let \(\mathcal F\) be a finite union-closed family containing a nonempty set.
If its union has at most eight elements, some element \(k\) satisfies
\[
\sum_{A\in\mathcal F:\ k\notin A} (|A|+1)
  \;\le\;
\sum_{A\in\mathcal F:\ k\in A} |A|.
\]
This is an order bound for [MathOverflow 490051](https://mathoverflow.net/questions/490051), not a proof of the unrestricted conjecture.

## Proof structure

* Families containing a singleton or a pair are handled by the general
  toggling and pair-score arguments. The previously proved seven-point
  theorem covers smaller universes.
* On eight points, write \(t,q,f,s,e\) for the numbers of sets of sizes
  3, 4, 5, 6, and 7. Averaging the signed contributions over the ground
  set gives the sufficient inequality
  \(11t+4q\le 63+7f+22s+41e\). A complementary bound counts joins of quartics.
* In `CardinalityEightTripleIncidence.lean`, ordered pairs of distinct
  triples are charged to their unions, giving
  \(t(t-1)\le12q+30f+20s\). Counting triples inside all five- and
  six-sets, including missing sets, gives \(10t\le224+6f\) and
  \(t\le28+s\). Missing quintics contain at most four triples, and
  missing sextics contain at most ten by pairing complementary triples.
* An uncovered quartic limits the family to fourteen triples. Otherwise,
  every quartic lies in a sextic. For collections of four through eight
  sextics, classify their two-element complements up to relabeling.
  The quartics form a clique in the graph that forbids pairs forcing a
  missing sextic. The resulting quartic caps feed the incidence bounds.
  A seven-sextic star instead uses its common seven-point score support.
* The remaining cases with few seven-sets use smaller score supports
  and the checked eligible lower-set lists determined by witness sextics.

The finite tables certify relabelings and bounded clique checks, not a
numerical approximation to the weighted inequality. The abstract Lean
lemmas connect every finite check to the original set family. The final
`#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound`.

Toolchain: Lean 4.33.1, using the Mathlib revision from the Left to Solve
workbench for this series. Build the local dependencies before checking
the entry point. All new proof modules were checked with warnings as errors.
