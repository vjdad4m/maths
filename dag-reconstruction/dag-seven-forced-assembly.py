"""Generate bounded fan-in Lean modules for a complete order-seven replay."""
from pathlib import Path
import argparse

BASE = """import DagSevenForcedIndex
import DagSevenForcedSound
import DagSevenFullTagSound

namespace DagSeven

/-- Assemble the 8,192 checked blocks using Euclidean division of a mask. -/
theorem forcedWitnessAll
    (cover : ∀ b : Fin 8192, ∀ i : Fin 256, ForcedWitness (forcedIndex b i))
    (m : Mask) : ForcedWitness m := by
  let b : Fin 8192 := ⟨m.val/256,by
    have hm := m.isLt
    change m.val < 2097152 at hm
    omega⟩
  let i : Fin 256 := ⟨m.val%256, Nat.mod_lt _ (by decide)⟩
  have eq : forcedIndex b i=m := by
    apply Fin.ext
    change 256*(m.val/256)+m.val%256=m.val
    omega
  rw [←eq]; exact cover b i

theorem reconstruct_seven_from_blocks
    (cover : ∀ b : Fin 8192, ∀ i : Fin 256, ForcedWitness (forcedIndex b i))
    {G H : DagPathSquare.Graph 7}
    (d : DagPathSquare.SameDeck G H) (g : WellFounded (fun i j=>G i j=true)) :
    DagPathSquare.Iso G H :=
  reconstruct_seven_from_replay full_tag_sound (fun m _ => forcedWitnessAll cover m) d g

#print axioms reconstruct_seven_from_blocks
end DagSeven
"""


def write(out, name, body):
    path = out / (name + ".lean")
    if not path.exists() or path.read_text() != body:
        path.write_text(body)


def generate(out):
    out.mkdir(parents=True, exist_ok=True)
    write(out, "DagSevenForcedAssemble", BASE)
    for group in range(512):
        start = 16 * group
        children = range(start, start + 16)
        imports = "".join(f"import DagSevenForcedBlock{b:04}\n" for b in children)
        code = f"""
namespace DagSeven

theorem forced_group_{group:03} (j : Fin 16) (i : Fin 256) :
    ForcedWitness (forcedIndex ⟨{start}+j.val, by have := j.isLt; omega⟩ i) := by
  fin_cases j
"""
        lines = "".join(f"  · exact forced_block_{b:04} i\n" for b in children)
        write(out, f"DagSevenForcedGroup{group:03}", imports + code + lines + "\nend DagSeven\n")
    for outer in range(32):
        children = range(16 * outer, 16 * (outer + 1))
        imports = "".join(f"import DagSevenForcedGroup{g:03}\n" for g in children)
        code = f"""
namespace DagSeven

theorem forced_outer_{outer:02} (g j : Fin 16) (i : Fin 256) :
    ForcedWitness (forcedIndex ⟨{256 * outer}+16*g.val+j.val,
      by have := g.isLt; have := j.isLt; omega⟩ i) := by
  fin_cases g
"""
        lines = "".join(f"  · exact forced_group_{g:03} j i\n" for g in children)
        write(out, f"DagSevenForcedOuter{outer:02}", imports + code + lines + "\nend DagSeven\n")
    write(out, "DagSevenForcedFirstSlice", """import DagSevenForcedOuter00
import DagSevenFullTagSound

open DagPathSquare
namespace DagSeven

/-- All 65,536 masks in the first contiguous slice pass the checked replay. -/
theorem first_slice_witness (m : Mask) (hm : m.val < 65536) : ForcedWitness m := by
  let g : Fin 16 := ⟨m.val/4096, by omega⟩
  let j : Fin 16 := ⟨(m.val%4096)/256, by omega⟩
  let i : Fin 256 := ⟨m.val%256, Nat.mod_lt _ (by decide)⟩
  have eq : forcedIndex ⟨0+16*g.val+j.val,
      by have := g.isLt; have := j.isLt; omega⟩ i = m := by
    apply Fin.ext
    change 256*(0+16*(m.val/4096)+(m.val%4096)/256)+m.val%256=m.val
    omega
  rw [←eq]; exact forced_outer_00 g j i

theorem first_slice_iso (m : Mask) (hm : m.val < 65536) (low : IsFastMinimum m) :
    Iso (graph m) (graph (decode fullBucket 32 (key (graph m)))) := by
  obtain ⟨data,h⟩ := first_slice_witness m hm
  exact verifyFactored_sound h low full_tag_sound

#print axioms first_slice_iso
end DagSeven
""")
    write(out, "DagSevenForcedFirstEighth", """import DagSevenForcedOuter00
import DagSevenForcedOuter01
import DagSevenForcedOuter02
import DagSevenForcedOuter03
import DagSevenFullTagSound

open DagPathSquare
namespace DagSeven

private theorem first_eighth_outer (k : Fin 4) (g j : Fin 16) (i : Fin 256) :
    ForcedWitness (forcedIndex ⟨256*k.val+16*g.val+j.val,
      by have := k.isLt; have := g.isLt; have := j.isLt; omega⟩ i) := by
  fin_cases k
  · exact forced_outer_00 g j i
  · exact forced_outer_01 g j i
  · exact forced_outer_02 g j i
  · exact forced_outer_03 g j i

/-- All 262,144 masks in the first contiguous slice pass the checked replay. -/
theorem first_eighth_witness (m : Mask) (hm : m.val < 262144) : ForcedWitness m := by
  let k : Fin 4 := ⟨m.val/65536, by omega⟩
  let g : Fin 16 := ⟨(m.val%65536)/4096, by omega⟩
  let j : Fin 16 := ⟨(m.val%4096)/256, by omega⟩
  let i : Fin 256 := ⟨m.val%256, Nat.mod_lt _ (by decide)⟩
  have eq : forcedIndex ⟨256*k.val+16*g.val+j.val,
      by have := k.isLt; have := g.isLt; have := j.isLt; omega⟩ i = m := by
    apply Fin.ext
    change 256*(256*(m.val/65536)+16*((m.val%65536)/4096)+(m.val%4096)/256)+m.val%256=m.val
    omega
  rw [←eq]
  exact first_eighth_outer k g j i

theorem first_eighth_iso (m : Mask) (hm : m.val < 262144) (low : IsFastMinimum m) :
    Iso (graph m) (graph (decode fullBucket 32 (key (graph m)))) := by
  obtain ⟨data,h⟩ := first_eighth_witness m hm
  exact verifyFactored_sound h low full_tag_sound

#print axioms first_eighth_iso
end DagSeven
""")
    write(out, "DagSevenForcedFirstQuarter", """import DagSevenForcedOuter00
import DagSevenForcedOuter01
import DagSevenForcedOuter02
import DagSevenForcedOuter03
import DagSevenForcedOuter04
import DagSevenForcedOuter05
import DagSevenForcedOuter06
import DagSevenForcedOuter07
import DagSevenFullTagSound

open DagPathSquare
namespace DagSeven

private theorem first_quarter_outer (k : Fin 8) (g j : Fin 16) (i : Fin 256) :
    ForcedWitness (forcedIndex ⟨256*k.val+16*g.val+j.val,
      by have := k.isLt; have := g.isLt; have := j.isLt; omega⟩ i) := by
  fin_cases k
  · exact forced_outer_00 g j i
  · exact forced_outer_01 g j i
  · exact forced_outer_02 g j i
  · exact forced_outer_03 g j i
  · exact forced_outer_04 g j i
  · exact forced_outer_05 g j i
  · exact forced_outer_06 g j i
  · exact forced_outer_07 g j i

/-- All 524,288 masks in the first contiguous slice pass the checked replay. -/
theorem first_quarter_witness (m : Mask) (hm : m.val < 524288) : ForcedWitness m := by
  let k : Fin 8 := ⟨m.val/65536, by omega⟩
  let g : Fin 16 := ⟨(m.val%65536)/4096, by omega⟩
  let j : Fin 16 := ⟨(m.val%4096)/256, by omega⟩
  let i : Fin 256 := ⟨m.val%256, Nat.mod_lt _ (by decide)⟩
  have eq : forcedIndex ⟨256*k.val+16*g.val+j.val,
      by have := k.isLt; have := g.isLt; have := j.isLt; omega⟩ i = m := by
    apply Fin.ext
    change 256*(256*(m.val/65536)+16*((m.val%65536)/4096)+(m.val%4096)/256)+m.val%256=m.val
    omega
  rw [←eq]
  exact first_quarter_outer k g j i

theorem first_quarter_iso (m : Mask) (hm : m.val < 524288) (low : IsFastMinimum m) :
    Iso (graph m) (graph (decode fullBucket 32 (key (graph m)))) := by
  obtain ⟨data,h⟩ := first_quarter_witness m hm
  exact verifyFactored_sound h low full_tag_sound

#print axioms first_quarter_iso
end DagSeven
""")
    imports = "".join(f"import DagSevenForcedOuter{k:02}\n" for k in range(32))
    code = """
namespace DagSeven
set_option maxHeartbeats 1500000

theorem forced_outer_all (k : Fin 32) (g j : Fin 16) (i : Fin 256) :
    ForcedWitness (forcedIndex ⟨256*k.val+16*g.val+j.val,
      by have := k.isLt; have := g.isLt; have := j.isLt; omega⟩ i) := by
  fin_cases k
"""
    lines = "".join(f"  · exact forced_outer_{k:02} g j i\n" for k in range(32))
    close = """
theorem forced_all (b : Fin 8192) (i : Fin 256) :
    ForcedWitness (forcedIndex b i) := by
  let k : Fin 32 := ⟨b.val/256, by have := b.isLt; omega⟩
  let g : Fin 16 := ⟨(b.val%256)/16, by omega⟩
  let j : Fin 16 := ⟨b.val%16, Nat.mod_lt _ (by decide)⟩
  have eq : (⟨256*k.val+16*g.val+j.val,
      by have := k.isLt; have := g.isLt; have := j.isLt; omega⟩ : Fin 8192) = b := by
    apply Fin.ext
    change 256*(b.val/256)+16*((b.val%256)/16)+b.val%16=b.val
    omega
  rw [←eq]
  exact forced_outer_all k g j i

theorem reconstruct_seven_checked {G H : DagPathSquare.Graph 7}
    (d : DagPathSquare.SameDeck G H) (g : WellFounded (fun i j=>G i j=true)) :
    DagPathSquare.Iso G H :=
  reconstruct_seven_from_blocks forced_all d g

#print axioms reconstruct_seven_checked
end DagSeven
"""
    write(out, "DagSevenForcedAll", "import DagSevenForcedAssemble\n" + imports + code + lines + close)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    generate(parser.parse_args().out)
