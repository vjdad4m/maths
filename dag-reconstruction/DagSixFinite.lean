import DagSixScoreSound
import DagSixChecks00
import DagSixChecks01
import DagSixChecks02
import DagSixChecks03
import DagSixChecks04
import DagSixChecks05
import DagSixChecks06
import DagSixChecks07
import DagSixChecks08
import DagSixChecks09
import DagSixChecks10
import DagSixChecks11
import DagSixChecks12
import DagSixChecks13
import DagSixChecks14
import DagSixChecks15
import DagSixChecks16
import DagSixChecks17
import DagSixChecks18
import DagSixChecks19
import DagSixChecks20
import DagSixChecks21
import DagSixChecks22
import DagSixChecks23
import DagSixChecks24
import DagSixChecks25
import DagSixChecks26
import DagSixChecks27
import DagSixChecks28
import DagSixChecks29
import DagSixChecks30
import DagSixChecks31
import DagSixChecks32
import DagSixChecks33
import DagSixChecks34
import DagSixChecks35
import DagSixChecks36
import DagSixChecks37
import DagSixChecks38
import DagSixChecks39
import DagSixChecks40
import DagSixChecks41
import DagSixChecks42
import DagSixChecks43
import DagSixChecks44
import DagSixChecks45
import DagSixChecks46
import DagSixChecks47
import DagSixChecks48
import DagSixChecks49
import DagSixChecks50
import DagSixChecks51
import DagSixChecks52
import DagSixChecks53
import DagSixChecks54
import DagSixChecks55
import DagSixChecks56
import DagSixChecks57
import DagSixChecks58
import DagSixChecks59
import DagSixChecks60
import DagSixChecks61
import DagSixChecks62
import DagSixChecks63

open DagPathSquare

namespace DagSix
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem certificates (b : Fin 64) : ∀ i : Fin 16,∀ j : Fin 32,Valid (chunkMask b i j) := by
  fin_cases b <;> first | exact checked_00 | exact checked_01 | exact checked_02 | exact checked_03 | exact checked_04 | exact checked_05 | exact checked_06 | exact checked_07 | exact checked_08 | exact checked_09 | exact checked_10 | exact checked_11 | exact checked_12 | exact checked_13 | exact checked_14 | exact checked_15 | exact checked_16 | exact checked_17 | exact checked_18 | exact checked_19 | exact checked_20 | exact checked_21 | exact checked_22 | exact checked_23 | exact checked_24 | exact checked_25 | exact checked_26 | exact checked_27 | exact checked_28 | exact checked_29 | exact checked_30 | exact checked_31 | exact checked_32 | exact checked_33 | exact checked_34 | exact checked_35 | exact checked_36 | exact checked_37 | exact checked_38 | exact checked_39 | exact checked_40 | exact checked_41 | exact checked_42 | exact checked_43 | exact checked_44 | exact checked_45 | exact checked_46 | exact checked_47 | exact checked_48 | exact checked_49 | exact checked_50 | exact checked_51 | exact checked_52 | exact checked_53 | exact checked_54 | exact checked_55 | exact checked_56 | exact checked_57 | exact checked_58 | exact checked_59 | exact checked_60 | exact checked_61 | exact checked_62 | exact checked_63

theorem all_valid (m : Mask) : Valid m := by
  let b : Fin 64 := ⟨m.val/512, by have := m.isLt; norm_num at this; omega⟩
  let i : Fin 16 := ⟨(m.val%512)/32, by omega⟩
  let j : Fin 32 := ⟨(m.val%512)%32, by omega⟩
  have e : chunkMask b i j=m := by
    apply Fin.ext
    change 512*(m.val/512)+32*((m.val%512)/32)+(m.val%512)%32=m.val
    omega
  rw [←e]
  exact certificates b i j

theorem canonical_iso (G : Graph 6) (gF : Forward G) : Iso G (graph (decode (key G))) := by
  have h := iso_of_valid (all_valid (pack G))
  rw [fastKey_spec sound_scores _ (graph_forward _),unpack G gF] at h
  exact h

theorem reconstruct_forward {G H : Graph 6} (gF : Forward G) (hF : Forward H)
    (d : SameDeck G H) : Iso G H := by
  obtain ⟨u,hu⟩ := canonical_iso G gF
  rw [key_eq d] at hu
  obtain ⟨v,hv⟩ := canonical_iso H hF
  refine ⟨u.trans v.symm,fun i j=>?_⟩
  rw [hu]
  simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using
    (hv (v.symm (u i)) (v.symm (u j))).symm

/-- Six-vertex DAGs are reconstructible from their deletion decks, even
against comparison digraphs not assumed acyclic. -/
theorem reconstruct_six {G H : Graph 6}
    (d : SameDeck G H) (g : WellFounded (fun i j=>G i j=true)) : Iso G H := by
  have h := DagRecognize.dag_recognizable (by decide : 3≤5) d g
  obtain ⟨σ,gF⟩ := topological_numbering G g
  obtain ⟨ρ,hF⟩ := topological_numbering H h
  have d' := deck_symm_dag (deck_rename_right σ (deck_symm_dag (deck_rename_right ρ d)))
  obtain ⟨u,hu⟩ := reconstruct_forward gF hF d'
  refine ⟨(σ.symm.trans u).trans ρ,fun i j=>?_⟩
  simpa only [rename,Equiv.apply_symm_apply,Equiv.trans_apply] using hu (σ.symm i) (σ.symm j)

#print axioms all_valid
#print axioms reconstruct_six
end DagSix
