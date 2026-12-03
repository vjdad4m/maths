# Six more exact twelve-point profiles with six singleton cores

These results cover six omission profiles for the cardinality-weighted
inequality of [MO-490051](https://mathoverflow.net/questions/490051).
Beyond the six singleton cores, the groups are:

| Replay name | Other groups | Exact leaves |
| --- | --- | ---: |
| `six-five-attached` | tied five-set with one attached point | 1 |
| `six-single-attached-five` | one singleton with one attachment and a tied five-set | 1 |
| `six-single-four-attached` | one singleton and one tied four-set, one attachment each | 1 |
| `six-two-singles-four` | two singleton cores with one attachment each, and a tied four-set | 1 |
| `six-single-two-four` | one singleton with two attachments and a tied four-set | 2 |
| `six-single-pair-three` | one singleton with one attachment, a tied pair, and a tied triple | 9 |

Each Lean theorem covers the whole stated profile, including families
with a member of size one or two. The unrestricted problem remains open.
From the matching Lean 4.33.1/Mathlib checkout:

```sh
dir=/absolute/path/to/maths/union-closed-lefttosolve-cardinality
for name in six-five-attached six-single-attached-five six-single-four-attached six-two-singles-four six-single-two-four six-single-pair-three; do
  lake env python3 "$dir/check-twelve-peripheral.py" "$name" || exit
done
```
