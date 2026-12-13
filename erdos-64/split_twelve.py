"""Group prefix proofs into independent modules for the larger replays."""

from collections import defaultdict
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import re
import sys

from split_proof import emit


def generate(folder, jobs, n=12):
    if n not in (12, 14) or jobs < 1:
        raise ValueError("supported orders are 12 and 14, with a positive part count")
    cut = 6 if n == 12 else 8
    buffer = StringIO()
    with redirect_stdout(buffer):
        emit(n)
    header = f"namespace Erdos64.Prefix.Split.Order{n}\nset_option maxHeartbeats 1500000\n"
    footer = f"end Erdos64.Prefix.Split.Order{n}\n"
    definitions = []
    prefix = []
    groups = defaultdict(list)
    owner = {}
    for line in buffer.getvalue().splitlines():
        if line.startswith("private def a"):
            i = int(re.match(r"private def a(\d+)", line)[1])
            if i == 0:
                owner[i] = (0, None)
            else:
                parent = int(re.search(r":= a(\d+)\.", line)[1])
                depth, group = owner[parent]
                owner[i] = (depth + 1, i if depth + 1 == cut else group)
            _, group = owner[i]
            # Keep order twelve byte-compatible. At larger orders, share
            # only the definitions down to the cut. Each part can check
            # the remaining definitions and their proofs independently.
            if n == 12 or group is None or group == i:
                definitions.append(line.removeprefix("private "))
            else:
                groups[group].append(line)
        if line.startswith("private theorem p"):
            i = int(re.match(r"private theorem p(\d+)", line)[1])
            _, group = owner[i]
            if group is None:
                prefix.append(line)
            else:
                groups[group].append(line.removeprefix("private ") if group == i else line)
        if line.startswith(("theorem refutation", "#print axioms")):
            prefix.append(line)

    def write(name, imports, declarations):
        content = [*(f"import {mod}" for mod in imports), "", header, *declarations, "", footer]
        (folder / f"{name}.lean").write_text("\n".join(content))

    write(f"States{n}", ["Split"], definitions)
    parts = [[] for _ in range(jobs)]
    for group in sorted(groups.values(), key=len, reverse=True):
        min(parts, key=len).extend(group)
    names = [f"Part{n}_{i}" for i in range(jobs)]
    for name, part in zip(names, parts):
        write(name, [f"States{n}"], part)
    write(f"Order{n}", names, prefix)
    print(f"order {n}: {len(owner)} states, {len(prefix)-2} upper nodes, "
          f"{len(groups)} subtrees, {[sum('theorem' in s for s in p) for p in parts]} nodes by part")


if __name__ == "__main__":
    generate(Path(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 12)
