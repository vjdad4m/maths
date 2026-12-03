# More exact twelve-point profiles with six singleton cores

These are complete omission profiles for the cardinality-weighted
inequality of [MO-490051](https://mathoverflow.net/questions/490051).
Beyond the six singleton cores, the groups are:

| Replay name | Other groups | Exact leaves |
| --- | --- | ---: |
| `six-single-two-peripheral-two-pairs` | one singleton with two peripheral points, and two plain tied pairs | 25 |
| `six-three-single-peripheral-pair-peripheral` | three singletons with one peripheral point each, and a tied pair with one peripheral point | 3 |
| `six-four-single-peripheral-pair` | four singletons with one peripheral point each, and a plain tied pair | 4 |
| `six-two-single-peripheral-pair-two-peripheral` | two singletons with one peripheral point each, and a tied pair with two peripheral points | 12 |

Each Lean theorem covers the whole stated profile, including families
with a member of size one or two. The unrestricted problem remains open.
From the matching Lean 4.33.1/Mathlib checkout:

```sh
dir=/absolute/path/to/maths/union-closed-lefttosolve-cardinality
for name in six-single-two-peripheral-two-pairs six-three-single-peripheral-pair-peripheral six-four-single-peripheral-pair six-two-single-peripheral-pair-two-peripheral; do
  lake env python3 "$dir/check-twelve-peripheral.py" "$name" || exit
done
```
