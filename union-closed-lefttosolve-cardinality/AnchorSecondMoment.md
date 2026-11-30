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
