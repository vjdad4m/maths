import DagMixedFourChecks00
import DagMixedFourChecks01
import DagMixedFourChecks02
import DagMixedFourChecks03
import DagMixedFourChecks04
import DagMixedFourChecks05
import DagMixedFourChecks06
import DagMixedFourChecks07
import DagMixedFourChecks08
import DagMixedFourChecks09
import DagMixedFourChecks10
import DagMixedFourChecks11
import DagMixedFourChecks12
import DagMixedFourChecks13
import DagMixedFourChecks14
import DagMixedFourChecks15

open DagPathSquare DagUniversal DagBalanced DagSourceLayer

namespace DagMixedFour
set_option maxHeartbeats 0
set_option maxRecDepth 25000

theorem all_groups (g : Fin 16) : ∀ b : Fin 8,∀ i : Fin 32,Valid (mask g b i) := by
  fin_cases g
  · exact group_00
  · exact group_01
  · exact group_02
  · exact group_03
  · exact group_04
  · exact group_05
  · exact group_06
  · exact group_07
  · exact group_08
  · exact group_09
  · exact group_10
  · exact group_11
  · exact group_12
  · exact group_13
  · exact group_14
  · exact group_15

theorem all_valid (m : Mask4) : Valid m := by
  let g : Fin 16 := ⟨m.val/256,by have := m.isLt; norm_num at this; omega⟩
  let b : Fin 8 := ⟨(m.val%256)/32,by omega⟩
  let i : Fin 32 := ⟨(m.val%256)%32,by omega⟩
  have e : mask g b i=m := by
    apply Fin.ext
    change 256*(m.val/256)+32*((m.val%256)/32)+(m.val%256)%32=m.val
    omega
  rw [←e]
  exact all_groups g b i

private theorem to_representative (G : Graph 4) (gl : Loopless G) (bg : Balanced G) :
    Iso G (graph4 (decode (key G))) := by
  have b : Balanced (graph4 (pack4 G)) := by rw [unpack4 G gl]; exact bg
  have h := witness_iso (all_valid (pack4 G) b)
  rw [unpack4 G gl,fast_spec G gl] at h
  exact h

/-- Every balanced loopless four-vertex digraph is reconstructible
from the full vertex-deletion deck, against any comparison digraph. -/
theorem reconstruct_four {G H : Graph 4}
    (deck : SameDeck G H) (gl : Loopless G) (bal : Balanced G) : Iso G H := by
  have hl := loopless_deck (by decide : 0<3) deck gl
  have bh := balance_from_order_four (by decide : 3≤3) deck bal
  obtain ⟨u,hu⟩ := to_representative G gl bal
  obtain ⟨v,hv⟩ := to_representative H hl bh
  rw [key_eq deck] at hu
  refine ⟨u.trans v.symm,fun i j=>?_⟩
  rw [hu]
  simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using
    (hv (v.symm (u i)) (v.symm (u j))).symm

#print axioms reconstruct_four
end DagMixedFour
