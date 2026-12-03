# More exact twelve-point profiles with six singleton cores

These are complete omission profiles for the cardinality-weighted
inequality of [MO-490051](https://mathoverflow.net/questions/490051).
Beyond the six singleton cores, the groups are:

| Replay name | Other groups | Exact leaves |
| --- | --- | ---: |
| `six-two-singles-triple-attached` | two singletons and a tied triple, one attachment at each | 1 |
| `six-three-singles-triple` | three singly attached singleton cores and a tied triple | 2 |
| `six-one-single-two-triple` | one singleton with one attachment and a triple with two | 3 |
| `six-two-single-one-triple` | one singleton with two attachments and a triple with one | 3 |
| `six-two-varied-singles-triple` | two singleton cores with one and two attachments, and a tied triple | 11 |

Each Lean theorem covers the whole stated profile, including families
with a member of size one or two. The unrestricted problem remains open.
From the matching Lean 4.33.1/Mathlib checkout:

```sh
dir=/absolute/path/to/maths/union-closed-lefttosolve-cardinality
for name in six-two-singles-triple-attached six-three-singles-triple six-one-single-two-triple six-two-single-one-triple six-two-varied-singles-triple; do
  lake env python3 "$dir/check-twelve-peripheral.py" "$name" || exit
done
```
