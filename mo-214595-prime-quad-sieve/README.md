# Periodic sieve for MO-214595

[MO-214595](https://mathoverflow.net/questions/214595) asks about simultaneous primality of \(10^{2^r}+1, +3, +7, +9\). For every \(r\ge360\), the Lean proof rules out **339 of the 360 residue classes modulo 360** for simultaneous primality. The checked table has ten modular rules using nine prime divisors. Squaring modulo a fixed divisor gives a finite-state sequence; the checker replays each claimed period and a proper divisor for every covered class. It verifies the exact coverage count.

This is a finite congruence sieve and does **not** resolve the 21 surviving classes or prove the original finiteness statement.
