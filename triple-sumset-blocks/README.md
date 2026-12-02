# Tripling sumsets with arbitrarily wide gaps

The finite disproof of [MathOverflow 427988](https://mathoverflow.net/questions/427988) is already known; the eight-element seed used here appears in [Left to Solve PR #103908](https://github.com/lefttosolve2/open-math-agents/pull/103908). This file proves a stronger family result in Lean, not a new submission for the settled statement.

For a set of nonnegative integers A and r ≥ 0, replace each a ∈ A by the block (3r+1)a + {0,…,r}. The triple sumset is exactly the union of complete blocks of length 3r+1 indexed by the triple sumset of A. With the cited eight-element seed, this yields sets in [0,B] (B = 52r+17) whose triple sumset covers [0,B] and [2B,3B] but misses exactly [25(3r+1),26(3r+1)−1] within [0,3B]. Thus the missing middle interval can be arbitrarily wide.

Checked with Lean 4.33.1 and warnings treated as errors. Both exported result audits use only propext, Classical.choice and Quot.sound.
