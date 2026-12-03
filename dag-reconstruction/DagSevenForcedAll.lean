import DagSevenForcedAssemble
import DagSevenForcedOuter00
import DagSevenForcedOuter01
import DagSevenForcedOuter02
import DagSevenForcedOuter03
import DagSevenForcedOuter04
import DagSevenForcedOuter05
import DagSevenForcedOuter06
import DagSevenForcedOuter07
import DagSevenForcedOuter08
import DagSevenForcedOuter09
import DagSevenForcedOuter10
import DagSevenForcedOuter11
import DagSevenForcedOuter12
import DagSevenForcedOuter13
import DagSevenForcedOuter14
import DagSevenForcedOuter15
import DagSevenForcedOuter16
import DagSevenForcedOuter17
import DagSevenForcedOuter18
import DagSevenForcedOuter19
import DagSevenForcedOuter20
import DagSevenForcedOuter21
import DagSevenForcedOuter22
import DagSevenForcedOuter23
import DagSevenForcedOuter24
import DagSevenForcedOuter25
import DagSevenForcedOuter26
import DagSevenForcedOuter27
import DagSevenForcedOuter28
import DagSevenForcedOuter29
import DagSevenForcedOuter30
import DagSevenForcedOuter31

namespace DagSeven
set_option maxHeartbeats 1500000

theorem forced_outer_all (k : Fin 32) (g j : Fin 16) (i : Fin 256) :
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
  · exact forced_outer_08 g j i
  · exact forced_outer_09 g j i
  · exact forced_outer_10 g j i
  · exact forced_outer_11 g j i
  · exact forced_outer_12 g j i
  · exact forced_outer_13 g j i
  · exact forced_outer_14 g j i
  · exact forced_outer_15 g j i
  · exact forced_outer_16 g j i
  · exact forced_outer_17 g j i
  · exact forced_outer_18 g j i
  · exact forced_outer_19 g j i
  · exact forced_outer_20 g j i
  · exact forced_outer_21 g j i
  · exact forced_outer_22 g j i
  · exact forced_outer_23 g j i
  · exact forced_outer_24 g j i
  · exact forced_outer_25 g j i
  · exact forced_outer_26 g j i
  · exact forced_outer_27 g j i
  · exact forced_outer_28 g j i
  · exact forced_outer_29 g j i
  · exact forced_outer_30 g j i
  · exact forced_outer_31 g j i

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
