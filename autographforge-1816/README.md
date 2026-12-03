# AutoGraphForge 1818: diameter versus Havel–Hakimi residue

**Proved on the numerical diameter domain:** every connected subcubic cograph of order at least two has diameter at most its Havel–Hakimi residue.

A connected cograph admits a join partition into two nonempty sides, with every edge between the sides present. Subcubicity bounds each side by three vertices, and the diameter is at most two. The Lean checker enumerates the possible degree counts on two to six vertices. It keeps only positive degrees at most three, each strictly less than the order, and an even sum. If the residue is below two, the only surviving lists are (1,1), (2,2,2), (3,3,3,3) and (3,3,3,1). The last cannot be graphical: the first three vertices would each be adjacent to the fourth. The others are complete graphs, with diameter one and positive residue.

The main AutoGraphForge numerical pipeline omits missing diameter values, as on disconnected graphs. The separate infinity-valued wrapper needs a different reading: on that reading the inequality without connectivity is false, and two isolated vertices are a Lean-checked counterexample. No counterexample is claimed on the connected domain.

[Graph theorem and wrapper distinction](Normalized1818.lean) · [Kernel-checked list audit](SmallResidue.lean) · [Cograph structure](CographStructure1818.lean) · [Sources](sources.md)
