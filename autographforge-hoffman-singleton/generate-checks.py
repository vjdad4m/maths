"""Generate bounded kernel checks for the packed Hoffman–Singleton table."""
import argparse
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("out", type=Path)
out = parser.parse_args().out
out.mkdir(parents=True, exist_ok=True)
head = ("import HoffmanSingletonPackedSound\nnamespace HoffmanSingleton\n"
        "set_option maxHeartbeats 0\nset_option maxRecDepth 20000\n\n")
for u in range(50):
    content = head + (
        f"theorem edge_{u:02} : ∀ v : Vertex,fastEdge {u} v=edge {u} v := by decide +kernel\n"
        f"theorem packed_{u:02} : ∀ v : Vertex,packedOkay {u} v := by decide +kernel\n"
        "\nend HoffmanSingleton\n"
    )
    file = out / f"HoffmanSingletonRow{u:02}.lean"
    if not file.exists() or file.read_text() != content:
        file.write_text(content)
