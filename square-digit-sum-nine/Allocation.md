# Odd lower exponent and a gap divisible by four

A putative root of n²=100(10^a+10^b)+16 with a≥b≥5 has n=8m+4 and
m(m+1)=2^(b−4)5^(b+2)(10^(a−b)+1). Lean proves the two coprime
prime-power blocks either both divide one of m,m+1, or there are two
complementary divisors of 10^(a−b)+1 that account for the difference 1.

When b is odd, b≥7, and a−b is a positive multiple of 4, every positive
divisor of 10^(a−b)+1 is 1 modulo 8: the fourth-power root forces order
exactly 8 modulo each prime divisor. Opposite allocation would make the
5-power side 5 modulo 8 and the 2-power side 0, so they cannot differ by 1.
The same-side theorem then applies and forces **4b<a+12** across this
entire residue class, with no remaining allocation assumption.

Standalone strict Lean 4.33.1 replay passed with only standard axioms.
This is a new domain exclusion, not the full Left to Solve H2 theorem.
