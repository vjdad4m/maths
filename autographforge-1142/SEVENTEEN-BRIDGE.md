# Seventeen-vertex planar pieces with an internal bridge

This concerns induced one-exit pieces of a triangle-free cubic planar graph, not the bridge-free pieces of the same order. Separating at an internal bridge gives a detached shore of order 9 or 11; the shore containing the exterior port has order 8 or 6 respectively. In the 8-vertex case the bridge and exterior ports are distinct.

## The eight-vertex shore

`EightTwoExitComplete.classify` proves that every planar triangle-free eight-vertex graph with degrees 2 or 3 and total degree 22 has one of two types. The proof uses a degree-three pivot and orders the four free labels. Lean checks the 66 remaining sorted words using 356 graph-derived clauses and 785 pure reverse-unit-propagation steps. Explicit relabelings reduce the words to five types before planarity, and three explicit subdivisions of K₃,₃ rule out the nonplanar types. Both planar types have two swappable degree-two ports.

## Verified examples at seventeen vertices

Five pairwise nonisomorphic pieces are realized in explicit connected, triangle-free, cubic planar graphs on 26 vertices:

- W0 and W1: a subdivided cube attached to either of the two eight-vertex shores.
- W2, W3 and W4: each of the three known eleven-vertex pieces attached to K₃,₃ minus one edge.

`SeventeenBridge.distinct_models` distinguishes the five using counts of common neighbors. The `SeventeenBridgeAmbient0` through `SeventeenBridgeAmbient4` modules give the ambient graphs and exact induced copies. Every model has exactly one internal bridge by explicit bypass walks for all other edges, and therefore no Hamiltonian cycle.
