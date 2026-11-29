# Independence number 222 in the 560-vertex Kneser-type graph

This resolves the exact-value question [MO 231319](https://mathoverflow.net/questions/231319). The vertices are disjoint pairs ((A,B)) with (|A|=3, |B|=2) on eight points, adjacent if one coordinate agrees and the other is disjoint.

The lower bound is an explicit 222-vertex independent set. For the upper bound, fixing (A) gives a fiber of at most four pairwise intersecting pairs, with equality only for a full star. A hypothetical independent set of size at least 223 has a subset of size 223. Its 56 fibers would consist of 55 full stars and one three-pair exceptional fiber. The exception is either a triangle or a three-edge star. Each disjoint pair of full triples gives a constraint on the two star centers, and each exceptional pair forbids two center choices for its complementary triple. Relabeling reduces the three exceptional-adjacent center choices to five patterns in each shape.

Each of those ten cases is refuted by a certificate of domain propagation and branching. Python produces untrusted certificates. Lean checks every operation and proves that it preserves any hypothetical admissible assignment. Every case finishes with an empty stack. The graph-to-certificate bridge and the exact maximum are proved in Lean, not assumed from executing the Python generator.

## Reproduce

Use the Left to Solve toolchain (Lean 4.33.1 and its pinned Mathlib, available from its project checkout) and Python 3. From a shell where `lean` and Mathlib are on the Lean search path, run `bash check.sh`. In a Mathlib checkout with dependencies built, you can use `lake env bash /absolute/path/to/kneser-231319/check.sh`. The final declaration is `OMA.solution`; the audit reports only `propext`, `Classical.choice`, and `Quot.sound`. The generated Lean files are reproducible from `generate.py` and intentionally not tracked in this folder.
