"""Group prefix proofs into independent modules for the order-12 replay."""

from collections import defaultdict
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import re
import sys

from split_proof import emit


def generate(folder, jobs):
    buffer = StringIO()
    with redirect_stdout(buffer):
        emit(12)
    header = "namespace Erdos64.Prefix.Split.Order12\nset_option maxHeartbeats 1500000\n"
    footer = "end Erdos64.Prefix.Split.Order12\n"
    definitions = []
    prefix = []
    groups = defaultdict(list)
    owner = {}
    for line in buffer.getvalue().splitlines():
        if line.startswith("private def a"):
            i = int(re.match(r"private def a(\d+)", line)[1])
            definitions.append(line.removeprefix("private "))
            if i == 0:
                owner[i] = (0, None)
            else:
                parent = int(re.search(r":= a(\d+)\.", line)[1])
                depth, group = owner[parent]
                owner[i] = (depth + 1, i if depth == 5 else group)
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

    write("States12", ["Split"], definitions)
    parts = [[] for _ in range(jobs)]
    for group in sorted(groups.values(), key=len, reverse=True):
        min(parts, key=len).extend(group)
    names = [f"Part12_{i}" for i in range(jobs)]
    for name, part in zip(names, parts):
        write(name, ["States12"], part)
    write("Order12", names, prefix)
    print(f"order 12: {len(definitions)} states, {len(prefix)-2} upper nodes, "
          f"{len(groups)} subtrees, {[len(p) for p in parts]} nodes by part")


if __name__ == "__main__":
    generate(Path(sys.argv[1]), int(sys.argv[2]))
