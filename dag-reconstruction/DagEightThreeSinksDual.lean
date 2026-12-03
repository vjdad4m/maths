import DagEightThreeSinksChecked
import DagSparseArcReconstruct

open Finset DagPathSquare DagArcCount DagUniversal DagSourceLayer

namespace DagEightThreeSinks

theorem reconstruct_eight_twenty_three_three_sources {G H : Graph 8}
    (deck : SameDeck G H) (acyc : WellFounded (fun i j=>G i j=true))
    (count : arcCount G univ=23) (sources : ThreeSinks (transpose G)) : Iso G H := by
  obtain ⟨e,forward⟩ := topological_numbering G acyc
  have wt : WellFounded (fun i j => transpose G i j=true) :=
    (InvImage.wf (fun i => (e.symm i).rev) wellFounded_lt).mono (fun i j h => by
      change (e.symm i).rev < (e.symm j).rev
      rw [Fin.rev_lt_rev]
      apply forward
      simpa only [rename,Equiv.apply_symm_apply,transpose] using h)
  have arc : arcCount (transpose G) univ=arcCount G univ := by
    unfold arcCount
    exact_mod_cast DagSparseArcReconstruct.sum_outdeg G
  exact transpose_iso (reconstruct_eight_twenty_three_three_sinks (transpose_deck deck)
    wt (arc.symm ▸ count) sources)

#print axioms reconstruct_eight_twenty_three_three_sources
end DagEightThreeSinks
