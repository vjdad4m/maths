# Three more coverage results for six singleton cores on twelve points

These exact omission profiles in the [MO-490051 cardinality-weighted
case](https://mathoverflow.net/questions/490051) each have six singleton
cores, plus the additional groups shown:

| Replay name | Other groups | Exact integer leaves |
| --- | --- | ---: |
| `six-pair-attached-triple` | A pair with one peripheral point, and a tied triple | 5 |
| `six-triple-three-attached` | A triple with three peripheral points | 6 |
| `six-four-two-attached` | A tied four-set with two peripheral points | 1 |

The complete profile theorems use only the standard kernel axioms and
cover families containing any member of size one or two directly. The
archive does not claim coverage of every twelve-point profile.

```sh
dir=/absolute/path/to/maths/union-closed-lefttosolve-cardinality
for name in six-pair-attached-triple six-triple-three-attached six-four-two-attached; do
  lake env python3 "$dir/check-twelve-peripheral.py" "$name" || exit
done
```
