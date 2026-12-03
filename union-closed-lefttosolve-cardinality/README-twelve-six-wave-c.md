# More exact twelve-point profiles with six singleton cores

These are complete omission profiles for the cardinality-weighted
inequality of [MO-490051](https://mathoverflow.net/questions/490051).
Beyond the six singleton cores, the groups are:

| Replay name | Other groups | Exact leaves |
| --- | --- | ---: |
| `six-single-pair-pair-attached` | one singly attached singleton, one plain tied pair and one singly attached tied pair | 16 |
| `six-single-three-triple` | one singleton with three peripheral points and one tied triple | 11 |
| `six-two-singles-two-pairs` | two singly attached singleton cores and two plain tied pairs | 12 |

Each Lean theorem covers the whole stated profile, including families
with a member of size one or two. The unrestricted problem remains open.
From the matching Lean 4.33.1/Mathlib checkout:

```sh
dir=/absolute/path/to/maths/union-closed-lefttosolve-cardinality
for name in six-single-pair-pair-attached six-single-three-triple six-two-singles-two-pairs; do
  lake env python3 "$dir/check-twelve-peripheral.py" "$name" || exit
done
```
