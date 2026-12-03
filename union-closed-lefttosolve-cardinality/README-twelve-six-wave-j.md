# More exact twelve-point profiles with six singleton cores

These are complete omission profiles for the cardinality-weighted
inequality of [MO-490051](https://mathoverflow.net/questions/490051).
Beyond the six singleton cores, the groups are:

| Replay name | Other groups | Exact leaves |
| --- | --- | ---: |
| `six_singleton_one_three_peripheral_and_pair` | a one-point and a three-point peripheral attached to different singletons, plus one two-point core | 57 |

Each Lean theorem covers the whole stated profile, including families
with a member of size one or two. The unrestricted problem remains open.
From the matching Lean 4.33.1/Mathlib checkout:

```sh
dir=/absolute/path/to/maths/union-closed-lefttosolve-cardinality
for name in six_singleton_one_three_peripheral_and_pair; do
  lake env python3 "$dir/check-twelve-peripheral.py" "$name" || exit
done
```
