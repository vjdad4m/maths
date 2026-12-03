# More exact twelve-point profiles with six singleton cores

These are complete omission profiles for the cardinality-weighted
inequality of [MO-490051](https://mathoverflow.net/questions/490051).
Beyond the six singleton cores, the groups are:

| Replay name | Other groups | Exact leaves |
| --- | --- | ---: |
| `six_four_singleton_peripheral_and_one_double_peripheral` | four one-point and one two-point peripheral groups on five distinct singleton cores | 5 |
| `six_all_singleton_peripheral` | a one-point peripheral attached to every singleton core | 2 |

Each Lean theorem covers the whole stated profile, including families
with a member of size one or two. The unrestricted problem remains open.
From the matching Lean 4.33.1/Mathlib checkout:

```sh
dir=/absolute/path/to/maths/union-closed-lefttosolve-cardinality
for name in six_four_singleton_peripheral_and_one_double_peripheral six_all_singleton_peripheral; do
  lake env python3 "$dir/check-twelve-peripheral.py" "$name" || exit
done
```
