# Domination and coloring

Let (D) be any dominating set in a triangle-free graph. Give the
vertices of (D) distinct colors. Outside (D), choose a neighbor in
(D) and use a separate color for each chosen neighbor. Two adjacent
vertices cannot choose the same neighbor, since that would make a
triangle. Thus the chromatic number is at most (2|D|).

This proves **5392**. A bipartite graph has chromatic number at most
two and clique number at most two, and any outer-connected dominating
set is nonempty. These observations settle **5354**, **5391**, and
**5393**. The analogous clique bounds for triangle-free and (K_4)-free
graphs settle **5394** and **5349**. The Lean statements avoid negative
subtraction in the catalogue's affine chromatic threshold.
