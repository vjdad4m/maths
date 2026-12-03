# A triangle-free counterexample to AutoGraphForge row 5015

Physical row [5015 of the pinned normalized catalogue](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5015) claims that a graph cannot be triangle-free when its largest Laplacian eigenvalue is less than 1.5 times its adjacency spectral radius.

The Hoffman–Singleton graph is triangle-free, has adjacency spectral radius 7, and has largest Laplacian eigenvalue 10. Thus it violates the proposed implication: 10 < 10.5. We use Robertson's pentagon/pentagram construction, described by [Paul Hafner](https://link.springer.com/article/10.1023/A:1025136524481). This is a formal counterexample for the catalogue entry, not a new graph or a new computation of its spectrum.

Lean verifies the proposed adjacency bitsets against the modular edge rule, then verifies each common-neighbor count with packed intersections. The count is 7 on the diagonal, 0 at adjacent pairs, and 1 at distinct nonadjacent pairs. In particular there is no triangle. The counts give `A²+A=6I+J`, with `J` the all-ones matrix. The adjacency eigenvalues are among 7, 2 and −3. The constant vector supplies the root 7, and the proof constructs a nonzero −3 eigenvector using the projector `A−2I` on a zero-sum vector. The Laplacian is `7I−A`.

The same example cannot be properly colored using three colors. The companion formal bound in [ColorModeSpectralBound.lean](../autographforge-star-spectra/ColorModeSpectralBound.lean) is `k a ≤ (k−1) s` for any adjacency eigenvalue `a` and Laplacian spectral upper bound `s` of a graph with a proper coloring on `k≥2` colors. Its proof averages real Rayleigh quotients over centered color indicator vectors. It does not import the four-color theorem.

Replay with Bash 4+, Lean 4.33.1 and a matching built Mathlib checkout:

```sh
lake env bash /path/to/maths/autographforge-hoffman-singleton/check.sh
```

The [final theorem](AutoGraphForge5015.lean) and the non-three-colorability corollary use only the standard kernel axioms. The generated row files are recreated locally by the replay script.
