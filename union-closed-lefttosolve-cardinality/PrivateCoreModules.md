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
