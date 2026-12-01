# Squares with decimal digit sum nine

The exact open step [MO 461569.R1.H2](https://lefttosolve.com/p/mo-461569.R1.H2) asks to rule out
`n² = 100(10^a + 10^b) + 16` for `n > 375501` and `b ≤ a`. This is one of four
steps of [MO 461569](https://mathoverflow.net/questions/461569).

`SquareSuffix16.lean` verifies four results in Lean, with only the standard axioms:
- If the high exponent is even and the lower exponent is at most half as high,
  the candidate lies between explicit consecutive squares.
- All of the factor `5^(b+2)` must divide one of `n-4` and `n+4`, since
  their difference is eight. Consequently `5^(b+2) ≤ n+4`.
- The diagonal `a=b` is impossible for `n>4`.
- The only exponent residue pairs modulo three allowed by reduction modulo
  37 are `(1,2)`, `(2,1)`, and `(2,2)`. Neither exponent can be zero.

This is checked progress toward the exact step, not a solution of it. The
remaining cases have unequal exponents and evade the square-gap and
five-adic inequalities. No submission is claimed.
