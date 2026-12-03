# Three twelve-point union-closed omission profiles with attached points

Each of the following is a complete profile for the cardinality-weighted
inequality of [MO-490051](https://mathoverflow.net/questions/490051).
All three have six singleton cores. The remainder is as follows:

| Replay name | Other omission cores and attachments | Exact leaves |
| --- | --- | ---: |
| `six-pair-pair` | One tied pair and one tied pair with two attached points | 13 |
| `six-pair-triple` | One tied pair and one tied triple with one attached point | 3 |
| `six-two-pair-attachments` | Two tied pairs with one attached point each | 5 |

The exported theorem for each profile includes families with a member of
size one or two. The profiles are distinct; the unrestricted twelve-point
problem remains open.

From the matching Lean 4.33.1/Mathlib checkout, run:

```sh
dir=/absolute/path/to/maths/union-closed-lefttosolve-cardinality
for name in six-pair-pair six-pair-triple six-two-pair-attachments; do
  lake env python3 "$dir/check-twelve-peripheral.py" "$name" || exit
done
```

The driver verifies a SHA-256 manifest and replays the archived sources
without running the numerical search. All three top-level theorems use
only the standard Lean kernel axioms.
