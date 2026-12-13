"""Emit proof modules in descending depth, with transfers after their sources.

Each grow or retire step adds one to the depth. A transfer fixes
the retired label and prefix size, so both sides are on the same level.
Only the source needs to be shared with its transfers inside that level.
"""

from collections import defaultdict
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import re
import sys
from split_proof import emit


def build(folder, n, jobs):
    if n not in (12, 14, 16) or jobs < 1:
        raise ValueError("use order 12, 14 or 16 and a positive module count")
    buffer = StringIO()
    with redirect_stdout(buffer):
        emit(n, compact=True)
    header = f"namespace Erdos64.Prefix.Split.Order{n}\nset_option maxHeartbeats 1500000\n"
    footer = f"end Erdos64.Prefix.Split.Order{n}\n"
    states = []
    depth = {}
    top = []
    proof = defaultdict(dict)
    refs = defaultdict(list)
    for line in buffer.getvalue().splitlines():
        if line.startswith("private def a"):
            i = int(re.match(r"private def a(\d+)", line)[1])
            states.append(line.removeprefix("private "))
            depth[i] = 0 if i == 0 else depth[int(re.search(r":= a(\d+)\.", line)[1])] + 1
        if line.startswith("private theorem p"):
            i = int(re.match(r"private theorem p(\d+)", line)[1])
            target = re.search(r"\.transfer a(\d+)", line)
            if depth[i] < 8:
                top.append(line)
            elif target:
                j = int(target[1])
                assert depth[i] == depth[j]
                refs[j].append(line.removeprefix("private "))
            else:
                proof[depth[i]][i] = line.removeprefix("private ")
        if line.startswith(("theorem refutation", "#print axioms")):
            top.append(line)

    def write(name, imports, declarations):
        content = [*(f"import {mod}" for mod in imports), "", header, *declarations, "", footer]
        (folder / f"{name}.lean").write_text("\n".join(content))

    print(f"order {n}: {len(states)} states, {len(top)-2} upper nodes, "
          f"{sum(len(group) for group in refs.values())} deep transfers")
    imports = [f"Basis{n}"]
    # Split the state declarations too. This avoids deep recursion in
    # linters on a single module with thousands of commands.
    shared = []
    batches = [[] for _ in range(jobs)]
    owners = {}
    for i, line in enumerate(states):
        if depth[i] <= 8:
            shared.append(line)
            continue
        parent = int(re.search(r":= a(\d+)\.", line)[1])
        if depth[i] == 9:
            owners[i] = min(range(jobs), key=lambda j: len(batches[j]))
        else:
            owners[i] = owners[parent]
        batches[owners[i]].append(line)
    write(f"Shared{n}", ["Transfer"], shared)
    batch_names = [f"Batch{n}_{i}" for i in range(jobs)]
    for name, part in zip(batch_names, batches):
        write(name, [f"Shared{n}"], part)
    write(imports[0], batch_names, [])
    for d in sorted(proof, reverse=True):
        parts = [[] for _ in range(jobs)]
        for i, line in sorted(proof[d].items(), key=lambda p: -len(refs[p[0]])):
            min(parts, key=len).extend([line, *refs[i]])
        names = [f"Layer{n}_{d}_{i}" for i in range(jobs)]
        for name, part in zip(names, parts):
            write(name, imports, part)
        imports = names
        print(d, sum(map(len,parts)), list(map(len,parts)))
    write(f"Order{n}", imports, top)


if __name__ == "__main__":
    build(Path(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
