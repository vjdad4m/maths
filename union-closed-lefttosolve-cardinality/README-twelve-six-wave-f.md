# More exact twelve-point profiles with six singleton cores

These are complete omission profiles for the cardinality-weighted
inequality of [MO-490051](https://mathoverflow.net/questions/490051).
Beyond the six singleton cores, the groups are:

| Replay name | Other groups | Exact leaves |
| --- | --- | ---: |
| `six-single-peripheral-pair-three-peripheral` | one singleton with one peripheral point and a tied pair with three peripheral points | 16 |
| `six-single-one-two-peripheral-pair-peripheral` | two singletons with respectively one and two peripheral points, and a tied pair with one peripheral point | 20 |

Each Lean theorem covers the whole stated profile, including families
with a member of size one or two. The unrestricted problem remains open.
From the matching Lean 4.33.1/Mathlib checkout:

```sh
dir=/absolute/path/to/maths/union-closed-lefttosolve-cardinality
for name in six-single-peripheral-pair-three-peripheral six-single-one-two-peripheral-pair-peripheral; do
  lake env python3 "$dir/check-twelve-peripheral.py" "$name" || exit
done
```
