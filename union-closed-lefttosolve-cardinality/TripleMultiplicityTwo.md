# Generating triples with point multiplicity at most two

Let \(H\) be a nonempty system of three-element sets. If each
point belongs to at most two members of \(H\), the family of
all unions of members of \(H\) satisfies the cardinality-weighted
union-closed inequality. This is a complete result for this class,
with no bound on its order.

The proof splits into four structural cases.

1. **A point occurs only once.** Its generator is an anchor with at
   most two points of contact with the other generators. The untied
   two-gate proof supplies a witness.
2. **Two generators share two points.** Their common points form a
   private core, because both occurrences are used up. The two
   remaining points are its petals; the private-core theorem applies.
3. **Three generators form a triangle of pairwise intersections.**
   The three intersection points are private to this module, so
   the private triangle theorem supplies a witness.
4. **Three generators form an induced path.** The two consecutive
   intersections are private to the path. The five other points
   are gates, which outside generators are free to use. The
   private three-generator path theorem supplies a witness.

If neither of the first two cases applies, take two distinct points
of any generator. Each occurs in another generator, and those two
other generators are distinct. They are either disjoint (path) or
intersect in one point (triangle). There are no remaining cases.

## How the path certificate works

For each fixed exterior, the local traces are closed under adding
any union of the three module generators. A negative local output
can be paired with credit from a positive output reachable by
such an addition. Two sparse integer certificates pay the ordinary
and weighted deficits, respectively. In every allowed local
subfamily, any activated source brings along its credited targets.
The kernel checks the source and target totals and all permitted
additions. There is no finite enumeration of the ambient families.

- General sparse proof: `CardinalitySparseTransport.lean` and
  `CardinalityMaskTransport.lean`.
- Fixed path certificate: `CardinalityPathMaskData.lean`,
  `CardinalityPathMaskOrdinary.lean`, `CardinalityPathMaskWeighted.lean`.
- Arbitrary ambient path theorem: `CardinalityPathModule.lean` and
  `CardinalityTriplePathCriterion.lean`.
- Main theorem: `cardinalityWeighted_generated_triples_multiplicity_two`
  in `CardinalityTriplesMultiplicityTwo.lean`.

The full conjecture, including unrestricted generating systems
in which points may occur more often, remains open here.

The companion theorem
`cardinalityWeighted_generated_rank_three_multiplicity_two` also
allows generators of size 0, 1, or 2. A singleton or pair directly
supplies a local witness, and an empty generator can be erased
without changing the generated family. The only excluded system
is one that uses no points.
