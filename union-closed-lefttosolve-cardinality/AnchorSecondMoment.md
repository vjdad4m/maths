# A second-moment test for untied gates

Fix an anchor member \(T\) of a union-closed family and a nonempty gate
set \(G\subseteq T\). Suppose each member either contains \(T\) or
meets it only within \(G\). Group members by their exterior
\(R=A\setminus T\). Write \(r=|R|\), \(g=|G|\), and
\(d_A=2|A\cap G|-g\).

In each occupied fiber \(S\), the full completion \(R\cup T\) is
present. Twice the weighted score summed over the gates, from this
fiber, is exactly
\[
 (2r+g+1)\sum_{A\in S} d_A
 + \sum_{A\in S} d_A^2
 - g|S| + 2g(|T|-g).
\]
The first sum is ordinary aggregate gate balance. If it is nonnegative
in every fiber, and each fiber's squared imbalances plus the anchor
bonus pay \(g|S|\), there is a weighted witness in \(G\).
A simpler sufficient size test is \(|S|+g\le 2|T|\), because
the full completion alone contributes \(g^2\) to the second moment.
See `CardinalityGateSecondMoment.lean`.

**Three untied gates.** A separate exact budget proves a witness for
three gates if every family member intersects the anchor. All three
singleton traces are allowed. More generally, empty traces are also
allowed as long as each fiber containing one has at least as many
two-point traces as singleton traces. When the exterior has size
\(r\), singletons cost \(r+3\), two-point traces earn \(r+1\), the
empty trace costs \(3(r+1)\), and the full anchor earns
\(3(r+|T|)\). There can be at most three singletons. See
`CardinalityThreeGateHitting.lean`.

The tests hold at arbitrary ambient order. They do not settle general
three-gate joins without a restriction on empty fibers, nor do they
solve the full weighted union-closed conjecture.

## Exact three-gate obstruction

`CardinalityThreeGateFiberObstructions.lean` classifies the negative
fibers exactly. Write \(e\) for the presence of the empty trace and
\(s,p,q\) for the counts of proper singleton, pair, and three-point
traces. The full trace \(T\) is excluded from these counts. The score is
\[
3(r+|T|)-3(r+1)e-(r+3)s+(r+1)p+3(r+3)q.
\]
Closure forces all pairs of available singleton traces, so
\(p\ge\binom{s}{2}\). The only negative possibilities have \(e=1\),
\(q=0\), and either:

- \((s,p)=(1,0)\) and \(r+6>3|T|\), or
- \((s,p)=(2,1)\) and \(r+8>3|T|\).

If all three gates fail globally, at least one of these two fiber types
must occur. In particular, if every exterior has size at most
\(3|T|-8\), one of the gates is a weighted witness. The classification
does not yet show how those two exceptional fibers interact across
different exteriors.

## The witness can lie outside a genuine three-gate anchor

The obvious next strengthening is false. In a 47-member union-closed
family on 16 points, choose a four-point anchor with exactly three
untied gates. The three gates each have score −1 and the fourth anchor
point has score −217. Every exterior point has nonnegative score.

For the construction, partition the twelve exterior points into three
groups of four, one group per gate. Use the empty exterior, the twelve
exteriors obtained by deleting one point from the whole exterior, and
the whole exterior. The empty exterior permits the empty and full
anchor traces. Each one-point deletion permits the empty trace, the
singleton of the gate assigned to the deleted point, and the full
anchor trace. The whole exterior permits every subset of the three
gates and the full anchor. Distinct one-point-deleted exteriors unite
to give the whole exterior, which allows every gate union. The
assignment and scores are verified in
`CardinalityThreeGatesCounterexample.lean`.

This is not a counterexample to the weighted conjecture. It shows that
a proof covering arbitrary three-gate anchors must sometimes look
outside the anchor.
