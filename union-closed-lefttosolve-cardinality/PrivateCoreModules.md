# Private core modules in generating systems

**Two petals.** Suppose a nonempty block \(K\) appears in only two
generators, \(K\cup\{x\}\) and \(K\cup\{y\}\), where \(x,y\) are
distinct and outside the block. No other generator meets \(K\).
One of \(x,y\) is a weighted witness, even when both points are
reused arbitrarily by other generators.

For the proof, group members by their exterior outside
\(T=K\cup\{x,y\}\). In a given fiber, a nonempty trace always
uses a petal. There are at most four traces using exactly one
petal, because the core is either present in full or absent.
The even-hub budget for the pair pays all of them, since
\(2|T|-2\ge4\). In the dual graph of a 2-regular generating
system of triples, this covers a private pair shared by exactly
two generators. See `CardinalityTwoPetalCore.lean`.

**General module transfer.** Split the generators into an internal
module and an arbitrary exterior part. The weighted score on a
chosen group of points in the module is the sum over exteriors
of two terms: the intrinsic weighted score of the module with
that exterior's input traces, and the exterior size times the
ordinary membership imbalance. Consequently a module can be
verified for all local inputs at its gates and then embedded
into a generating system of any order. The embedding preserves
both terms. See `CardinalityLocalModuleTransfer.lean` and
`CardinalityLocalModuleRelabel.lean`.

**Three-generator private triangle.** Take six distinct points,
three gates \(x_0,x_1,x_2\) and three private points
\(p_{01},p_{12},p_{20}\). Suppose the generating system contains
\[
 \{x_0,p_{01},p_{20}\},\quad
 \{x_1,p_{01},p_{12}\},\quad
 \{x_2,p_{12},p_{20}\},
\]
and no other generator uses any private point. Then one of the
three private points is a weighted witness, irrespective of how the
other generators use the gates. In the dual cubic graph of a
2-regular system of triples, this closes any simple triangle with
three distinct outgoing edges.

The local counting proof works for *any* input family \(J\) of gate
traces, not just union-closed inputs. Write \(j=|J|\). The layer with
zero private points is exactly \(J\). Each of the three distinct
two-private-point layers has at least \(\lceil j/2\rceil\) members:
adding the corresponding gate identifies at most two inputs. The
layer with all three private points has at least
\(\lfloor j/2\rfloor\) members, and contains the complete six-point
trace if \(J\) is nonempty. If \(j\ge5\), each of the three two-gate
traces can be reached using an input that avoids the omitted gate.
For \(2\le j\le4\), at least one such trace is enough.
These bounds pay both the ordinary and intrinsic weighted aggregate
on the private points. The exterior-transfer theorem then permits
arbitrary exterior sizes.

`CardinalityTriangleModuleKernel.lean` checks the local argument,
and `CardinalityTriangleModule.lean` transfers it to any ambient
ground set. Only the eight unions of the three internal generators
and their immediate configurations are fixed: no ambient family or
ground-set enumeration is used.

**Four-generator private square.** Use four distinct gates and four
distinct private points on a cyclic square. Each of the four
generators consists of its own gate and the two adjacent private
points. No other generator meets the private points. Then there
is a weighted witness among the eight local points, even with
arbitrary combinations of the gates in outside generators.

The internal traces split by their private points: none, the four
two-point signatures from individual generators, the four
three-point signatures from adjacent pairs, and the full private
square. Adding a gate to an input can identify at most two
inputs; adding two gates can identify at most four. A signed
sum lemma bounds the resulting loss by the exact possible
negative mass, rather than assuming the maps are injective.
The full-private-square layer pays the remaining deficit. The
argument considers arbitrary input trace families at once. The
finite calculations concern single local inputs and individual
module layers, not families on the ambient ground set.

See `CardinalitySquareModule.lean`,
`CardinalitySquareModuleData.lean`, and the reusable
`CardinalitySignedImageBudget.lean`.

**Five-generator private pentagon.** The same conclusion holds
for a pentagon with five private edge points and five distinct
gates, one per generator. Each generator uses its gate and its
two neighboring private points. The exterior can reuse the
gates arbitrarily and has no size limit.

Here the local ordinary and weighted budgets are certified by
sparse credit transfers (92 and 142 nonzero credits). Each
credit moves to an output obtained by adding an internal union,
so its destination is present whenever its source is present.
Lean checks the credit capacities and the permitted moves.
See `CardinalityPentagonModule.lean` and the three files it imports
with names beginning `CardinalityPentagonMask`. This does not
claim a uniform result for all cycle lengths.

**Any number of single-point petals.** Let \(K\) be a nonempty
private core and let \(G\) be a nonempty, disjoint set of petals.
The generators \(K\cup\{x\}\) for all \(x\in G\) force a weighted
witness among the petals and any fixed representative of \(K\), even
if other generators use arbitrary subsets of the petals. In fact the
proof works for any union-closed family containing the petal members,
as long as members meeting the core contain all of it and hit a petal.

Fix an exterior of size \(r\), write \(h=|K|\), \(m=|G|\), and weight
the core representative by \(m\) and each petal by one. A trace
\(A\subseteq G\) of size \(s\) without the core costs
\(2(m-s)(r+s+1)+s\). Charge \(2(r+s+1)\) to each of its one-petal
extensions and \(s\) to its identical petal trace if it is nonempty.
An output of size \(t\) receives at most \(2t(r+t)+t\), leaving
\(2ht-m\) after its own score pays the charges. The core-present
traces are upward closed on the petals, so these residuals sum to
a nonnegative number. The proof allows arbitrary size of both the
core and the petal set.

See `CardinalitySunflowerCore.lean` and `CardinalitySunflowerPayment.lean`.

**Indivisible petals of arbitrary sizes.** The same private-core result
holds when the petals are disjoint nonempty blocks of possibly
different sizes, provided each generator either contains a given
block in full or avoids it. The family-level theorem needs this
all-or-nothing property on its members. The core and petal blocks can
be larger than any fixed rank bound.

Charge a core-absent trace once for each missing point, adding that
point's entire block instead of the point alone. A receiving trace and
a charged point recover the source by subtracting the block. An
extension grows by at least one point, so the same score budget pays
all received charges. For the ordinary imbalance, adding a missing
block injects absence into presence for each of its points.

See `CardinalityTiedPetalPayment.lean` and
`CardinalityTiedPetalSunflower.lean`.
