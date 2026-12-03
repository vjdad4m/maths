# More exact twelve-point profiles with six singleton cores

These are complete omission profiles for the cardinality-weighted
inequality of [MO-490051](https://mathoverflow.net/questions/490051).
Beyond the six singleton cores, the groups are:

| Replay name | Other groups | Exact leaves |
| --- | --- | ---: |
| `six_three_singleton_peripheral_and_one_triple_peripheral` | three one-point peripherals and one three-point peripheral attached to four distinct singleton cores | 16 |

Each Lean theorem covers the whole stated profile, including families
with a member of size one or two. The unrestricted problem remains open.
From the matching Lean 4.33.1/Mathlib checkout:

```sh
dir=/absolute/path/to/maths/union-closed-lefttosolve-cardinality
for name in six_three_singleton_peripheral_and_one_triple_peripheral; do
  lake env python3 "$dir/check-twelve-peripheral.py" "$name" || exit
done
```
