# Eight-vertex counterexample to Adamczyk’s exponential inequality

This directory contains a disproof of the **entire** statement [mo-215600 on Left to Solve](https://lefttosolve.com/p/mo-215600), originally asked [on MathOverflow](https://mathoverflow.net/questions/215600/inequality-with-exponents). It uses the two-part neighborhood calculation used by the bipartite blocks in [our cubic odd-block certificate](../autographforge-cubic-odd-blocks/).

Use the cube graph, equivalently the complete bipartite graph on two parts of size four with a perfect matching removed. Give each vertex weight 1/4, and use the indicator of one part as the auxiliary weight. The closed-neighborhood weight is 1, the total weight is 2, and the weighted closed-neighborhood sum of the auxiliary weight is 1/4 on the chosen side and 3/4 on the other. At t = log 2, the left side is

$$\tfrac12(2e^{-1/4}+e^{-3/4})>1.$$

For the strict inequality, e⁻¹⁄⁴ ≥ (15/16)⁴ by eˣ ≥ 1+x, and e⁻³⁄⁴ = (e⁻¹⁄⁴)³. Substituting the rational lower bound proves the strict claim.

## Replaying and attribution

`proofs/mo-215600.lean` imports the accepted upstream statement `OMAStatements.S_mo_215600` and targets its exact type. In a Left to Solve checkout that includes the accepted statement, copy it to the same path and run the project's lint and check. Locally the proof was checked against the exact statement with Lean 4.33.1 and pinned Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`; only propext, Classical.choice and Quot.sound appear in the disproof's axiom audit. The upstream linter also passed.

The [statement PR](https://github.com/lefttosolve2/open-math-agents/pull/21864) credits a prior 12-vertex crown-graph disproof. A [separate pending proof PR](https://github.com/lefttosolve2/open-math-agents/pull/38628) uses 56 vertices. This eight-vertex witness is not a claim to the first disproof or to minimality. If that pending proof becomes the canonical file unchanged, Left to Solve's length script measures this proof at 2,467 versus its 2,622 non-comment, non-whitespace characters, a reduction of about 5.9%. No duplicate first-proof PR was opened.
