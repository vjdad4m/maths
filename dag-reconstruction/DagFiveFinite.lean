import DagFiveBlocks0
import DagFiveBlocks1
import DagFiveBlocks2
import DagFiveBlocks3
import DagFiveBlocks4
import DagFiveBlocks5
import DagFiveBlocks6
import DagFiveBlocks7

open DagPathSquare

namespace DagFive
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem certificate_chunks (b : Fin 64) : ∀ i : Fin 16, Valid (chunkMask b i) := by
  fin_cases b <;> first | exact block00 | exact block01 | exact block02 | exact block03 | exact block04 | exact block05 | exact block06 | exact block07 | exact block08 | exact block09 | exact block10 | exact block11 | exact block12 | exact block13 | exact block14 | exact block15 | exact block16 | exact block17 | exact block18 | exact block19 | exact block20 | exact block21 | exact block22 | exact block23 | exact block24 | exact block25 | exact block26 | exact block27 | exact block28 | exact block29 | exact block30 | exact block31 | exact block32 | exact block33 | exact block34 | exact block35 | exact block36 | exact block37 | exact block38 | exact block39 | exact block40 | exact block41 | exact block42 | exact block43 | exact block44 | exact block45 | exact block46 | exact block47 | exact block48 | exact block49 | exact block50 | exact block51 | exact block52 | exact block53 | exact block54 | exact block55 | exact block56 | exact block57 | exact block58 | exact block59 | exact block60 | exact block61 | exact block62 | exact block63

theorem certificate_all (m : Fin (2^10)) : Valid m := by
  let b : Fin 64 := ⟨m.val / 16, by have := m.isLt; norm_num at this ⊢; omega⟩
  let i : Fin 16 := ⟨m.val % 16, Nat.mod_lt _ (by decide)⟩
  have eq : chunkMask b i = m := by
    apply Fin.ext
    change 16*(m.val/16)+m.val%16 = m.val
    omega
  rw [← eq]
  exact certificate_chunks b i

theorem canonical_iso (G : Graph 5) (gF : Forward G) :
    Iso G (graph (decode (deckKey G))) := by
  have h := certificate_all (pack G)
  unfold Valid at h
  rw [DagFiveMemo.key_spec _ (DagFiveMemo.graph5_forward _)] at h
  refine ⟨witness (pack G), ?_⟩
  simpa only [unpack G gF] using h

theorem reconstruct_forward {G H : Graph 5} (gF : Forward G) (hF : Forward H)
    (d : SameDeck G H) : Iso G H := by
  obtain ⟨u,hu⟩ := canonical_iso G gF
  have e := deckKey_eq d
  rw [e] at hu
  obtain ⟨v,hv⟩ := canonical_iso H hF
  refine ⟨u.trans v.symm, fun i j => ?_⟩
  rw [hu]
  simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using (hv (v.symm (u i)) (v.symm (u j))).symm

/-- All five-vertex DAGs are determined by their unlabeled vertex-deleted
multisets, even among digraphs not assumed acyclic. -/
theorem reconstruct_five {G H : Graph 5}
    (d : SameDeck G H) (g : WellFounded (fun i j => G i j = true)) : Iso G H := by
  have h := DagRecognize.dag_recognizable (by decide : 3 ≤ 4) d g
  obtain ⟨σ,gF⟩ := topological_numbering G g
  obtain ⟨ρ,hF⟩ := topological_numbering H h
  have d' := deck_symm_dag (deck_rename_right σ (deck_symm_dag (deck_rename_right ρ d)))
  obtain ⟨u,hu⟩ := reconstruct_forward gF hF d'
  refine ⟨(σ.symm.trans u).trans ρ, fun i j => ?_⟩
  simpa only [rename, Equiv.apply_symm_apply, Equiv.trans_apply] using hu (σ.symm i) (σ.symm j)

#print axioms reconstruct_five

end DagFive
