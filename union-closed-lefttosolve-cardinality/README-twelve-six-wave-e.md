# More exact twelve-point profiles with six singleton cores

These are complete omission profiles for the cardinality-weighted
inequality of [MO-490051](https://mathoverflow.net/questions/490051).
Beyond the six singleton cores, the groups are:

| Replay name | Other groups | Exact leaves |
| --- | --- | ---: |
| `six-single-two-peripheral-pair-two-peripheral` | one singleton and one tied pair, each with two peripheral points | 14 |
| `six-tied-pair-four-peripheral` | one tied pair with four peripheral points | 61 |

Each Lean theorem covers the whole stated profile, including families
with a member of size one or two. The unrestricted problem remains open.
From the matching Lean 4.33.1/Mathlib checkout:

```sh
dir=/absolute/path/to/maths/union-closed-lefttosolve-cardinality
for name in six-single-two-peripheral-pair-two-peripheral six-tied-pair-four-peripheral; do
  lake env python3 "$dir/check-twelve-peripheral.py" "$name" || exit
done
```
