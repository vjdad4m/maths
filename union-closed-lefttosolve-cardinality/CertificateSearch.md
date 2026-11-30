# Regenerating candidate omission-shape certificates

For the cardinality-weighted inequality, the scripts here can search for
integer certificates and turn them into Lean source. This search is not
itself a proof. The Lean kernel must accept the resulting root theorem.

The search uses Python with NumPy and SciPy. An LP relaxation returns dual
multipliers in floating point; the search rounds the candidate multipliers
and recomputes the integer inequality without floating-point arithmetic.
Relabeling branches use transpositions that preserve the omission shape
and already fixed masks. The raw numerical gap is not used as evidence.

Example for the largest six-ten-set shape on eleven points:

```sh
python3 search_certificates.py 11 6 13 ./cert-six
python3 verify_candidate.py ./cert-six/complete.json
python3 emit_certificates.py ./cert-six/complete.json CardinalityElevenReplaySix
```

Run the emitter from the source directory, or place the emitted modules
beside the other Lean proofs in that directory. Verify the root with the
Lean 4.33.1 / Mathlib toolchain described in [ElevenPointCoverage.md](ElevenPointCoverage.md):

```sh
lake env python3 /path/to/maths/union-closed-lefttosolve-cardinality/replay.py \
  CardinalityElevenReplaySix
```

Use `--mode clique` both when searching and emitting if the search uses
common-union clique inequalities. The verifier checks both row types and
the finite relabeling data independently. A time limit, an open branch, or
a successful *candidate* search is not a Lean result. Progress is written as
atomic subtree files so the same search can reuse completed subtrees.

For dense profiles, `--mode dense` adds verified uniform-layer (Erdős–Ko–Rado)
constraints, and `--mode guarded` also adds the triple-escape constraints. Supply
the same mode to the emitter. In `--mode credit`, an admitted triple
has a checked lower bound on the weight of its disjoint members.
`--mode conditioned` also uses signed score inequalities, but only
when the anchor is already fixed present. `--mode overlap` currently
requires eleven points and all coatoms. Once masks 7 and 25 are known
present, it adds the verified five-point overlap inequalities, including
the 82-unit outside-fiber credit. The exact verifier and Lean legality
checks reject rows without their declared prerequisites.
For large dense leaves, [a checked tiling theorem](CardinalityElevenDenseTile.lean)
decomposes the exact lower sum into sixteen 128-mask calculations.
[The canonical mask bridge](CardinalityElevenCoatomMaskBridge.lean)
then connects verified conditional leaves and checked fixed masks
back to the ordinary family when all eleven ten-element members are present.
 The optional `--present` and `--absent` flags start from a fixed-mask
subproblem: its emitted root is a conditional tree, not a complete profile proof.

The root generated for one profile proves only that profile. Combining
several roots into an eleven-point theorem additionally needs a checked
omission-shape coverage argument.


For a twelve-point pairwise certificate, use the desired width in
the search and the explicit width in both subsequent commands:

```sh
python3 search_certificates.py 12 8 3 ./cert-twelve
python3 verify_candidate.py ./cert-twelve/complete.json --points 12
python3 emit_certificates.py ./cert-twelve/complete.json CardinalityTwelveReplay --points 12
```

Twelve-bit slot audits are emitted as sixteen separate 256-mask
checks so the kernel need not materialize the entire audit at once.
See [TwelvePointCoverage.md](TwelvePointCoverage.md) for the checked frontier.
