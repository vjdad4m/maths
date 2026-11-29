# Graffiti.pc #133: Left to Solve dominating nine-cycle step

[PR #77555](https://github.com/lefttosolve2/open-math-agents/pull/77555) splits the gap-at-least-four, radius-at-least-three step. H1 is the branch with a dominating induced nine-cycle and longest induced path of order at most eight.

The H1 solution uses the original [dominating-nine proof](../graffiti-133-dominating-nine/src/C9Main133.lean). The revised graph lift bounds the actual degree sum by 4n. The exact step requires an edge density strictly larger than that bound, so there is no need to port the local-independence comparison or prior large #133 proof. The complementary branch is not resolved here.

Exact proof target and reduction lint passed. The H1 file is intended for a separate upstream PR after the split is registered, not as a second file in the reduction PR.
