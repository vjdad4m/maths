"""Generate a strict Lean theorem for any contiguous prefix of full panels."""

import argparse
from pathlib import Path


def generate(out: Path, panels: int) -> str:
    if not 1 <= panels <= 32:
        raise ValueError("panels must be between 1 and 32")
    name = f"DagSevenForcedPrefix{panels:02}"
    scope = f"Prefix{panels:02}"
    bound = 65536 * panels
    imports = "".join(f"import DagSevenForcedOuter{k:02}\n" for k in range(panels))
    imports += "import DagSevenFullTagSound\n"
    body = f"""
open DagPathSquare
namespace DagSeven.{scope}
set_option maxHeartbeats 1500000

private theorem outer (k : Fin {panels}) (g j : Fin 16) (i : Fin 256) :
    ForcedWitness (forcedIndex ⟨256*k.val+16*g.val+j.val,
      by have := k.isLt; have := g.isLt; have := j.isLt; omega⟩ i) := by
  fin_cases k
"""
    body += "".join(f"  · exact forced_outer_{k:02} g j i\n" for k in range(panels))
    body += f"""
/-- All {bound:,} masks in the first {panels} panels have checked witnesses. -/
theorem witness (m : Mask) (hm : m.val < {bound}) : ForcedWitness m := by
  let k : Fin {panels} := ⟨m.val/65536, by omega⟩
  let g : Fin 16 := ⟨(m.val%65536)/4096, by omega⟩
  let j : Fin 16 := ⟨(m.val%4096)/256, by omega⟩
  let i : Fin 256 := ⟨m.val%256, Nat.mod_lt _ (by decide)⟩
  have eq : forcedIndex ⟨256*k.val+16*g.val+j.val,
      by have := k.isLt; have := g.isLt; have := j.isLt; omega⟩ i = m := by
    apply Fin.ext
    change 256*(256*(m.val/65536)+16*((m.val%65536)/4096)+(m.val%4096)/256)+m.val%256=m.val
    omega
  rw [←eq]
  exact outer k g j i

theorem iso (m : Mask) (hm : m.val < {bound}) (low : IsFastMinimum m) :
    Iso (graph m) (graph (decode fullBucket 32 (key (graph m)))) := by
  obtain ⟨data,h⟩ := witness m hm
  exact verifyFactored_sound h low full_tag_sound

#print axioms iso
end DagSeven.{scope}
"""
    out.mkdir(parents=True, exist_ok=True)
    path = out / (name + ".lean")
    content = imports + body
    if not path.exists() or path.read_text() != content:
        path.write_text(content)
    return name


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path)
    p.add_argument("panels", type=int)
    args = p.parse_args()
    print(generate(args.out, args.panels))
