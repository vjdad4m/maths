# When the powers of two and five land in the same factor

In [MO 461569.R1.H2](https://lefttosolve.com/p/mo-461569.R1.H2) a putative root satisfies n²=100(10^a+10^b)+16. If b≥5, a≥b and either n−4 or n+4 is a multiple of 125000*10^(b−4), then Lean proves **4b<a+12**. This sharply tightens the allowable exponents for the allocation where the large powers of two and five belong to the same factor of (n−4)(n+4).

Write r=b−4, d=a−b and C=15625*10^r. That allocation forces 10^d+1=u(Cu+1) or 10^d+1+u=Cu² for a positive u. First d>r by size. Then u is 1 or −1 mod 10^r, respectively. In the first branch u=1 is impossible by divisibility by 10. Consequently u has size at least 10^r−1 and both allocations force d>3r. These are inequalities in the natural numbers, not a computational scan.

Strict Lean 4.33.1 replay passed with standard axioms. The opposite-factor allocation and the full odd-exponent claim are unresolved here.
