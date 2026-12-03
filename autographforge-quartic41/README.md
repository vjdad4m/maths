# A 41-vertex witness for AutoGraphForge row 5015

The quartic-residue graph on the integers modulo 41 joins two vertices when their difference belongs to `{±1, ±4, ±10, ±16, ±18}`. Its triangle-free property was already established by [Budden, Calkins, Hack, Lambert and Thompson, Example 7](https://math.colgate.edu/~integers/l48/l48.pdf#page=15). Lean checks the difference set is sum-free and that the graph is 10-regular. Thus the adjacency spectral radius is 10.

The [spectral certificate](QuarticSpectrum41.lean) checks that every Laplacian root is strictly below `119/8 = 14.875`, below the row's threshold of 15. With adjacency matrix `A`, use the circulant `B = 5I+A`. Lean verifies four independent cyclic convolutions, proving the degree-five polynomial identity
```text
−B⁵ + 34B⁴ − 405B³ + 2057B² − 3886B + 465I = 0.
```
For a Laplacian root `a`, the same mode has `B`-eigenvalue `b = 15−a`. Substitution `t = 1−8b` sends the polynomial to a polynomial all of whose coefficients are positive. Therefore `t` cannot be nonnegative and `a < 119/8`.

This is a smaller example than the [50-vertex Hoffman–Singleton formal counterexample](../autographforge-hoffman-singleton/README.md). There is no minimum-order claim. The generator emits only finite proof obligations and isn't trusted: `decide +kernel` checks each convolution block. Replay with a built matching Mathlib and Lean 4.33.1:

```sh
lake env bash /path/to/maths/autographforge-quartic41/check.sh
```
