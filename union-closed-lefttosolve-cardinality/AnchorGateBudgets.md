# Witnesses from an anchor with untied gates

These results concern the cardinality-weighted union-closed inequality
([MO 490051](https://mathoverflow.net/q/490051)). A witness is a point
whose score is nonnegative, where a member of size \(a\) contributes
\(+a\) at a point it contains and \(-(a+1)\) otherwise.

Fix a member \(T\). A fiber consists of all members with the same
exterior \(R=A\setminus T\). Union closure puts the full completion
\(R\cup T\) in every occupied fiber.

- **Two arbitrary gates.** If every trace on \(T\) is full or contained
  in a chosen pair \(\{x,y\}\subseteq T\), one of those two points is a
  weighted witness. The points need not occur together. In particular,
  a generator that meets the other generators in at most two points
  gives a witness, provided the generator has at least two points.
  See `CardinalityTwoGateAnchor.lean` and
  `CardinalityGeneratedTwoGate.lean`.
- **Other shared points allowed.** Suppose every nonempty trace hits
  the chosen pair. In a fiber, a trace hitting both gates makes a
  positive contribution and a trace hitting just one costs exactly 1
  on their combined score. There is at most one empty trace. Paying
  for it out of the full completion leaves a surplus of
  \(2|T|-2\), independent of \(|R|\). If each fiber has at most that
  many single-gate traces, the pair contains a witness. When all
  proper traces are supported on a set of gates \(G\), at most
  \(2\cdot 2^{|G\setminus\{x,y\}|}\) single-gate traces are possible.
  As an example, three gates suffice if one particular gate never
  occurs as a singleton trace. See `CardinalityPairGateBudget.lean`
  and `CardinalityGateSupportBound.lean`.
- **Any even number of hubs.** Choose \(U\subseteq T\) with
  \(|U|=2k>0\). If every nonempty trace hits at least \(k\) hubs,
  a trace with exactly \(k\) hubs costs precisely \(k\), and a trace
  hitting more than \(k\) contributes nonnegatively. The full
  completion pays for the empty trace and at least \(2|T|-2\)
  exact-half traces. Thus, independently of \(k\) and of the
  exterior size, that same upper bound on the number of exact-half
  traces in every fiber gives a witness in \(U\). See
  `CardinalityEvenHubBudget.lean`.

None of the criteria assumes a bound on the size of the ambient ground set.
They are sufficient conditions, not a solution to the unrestricted conjecture.
