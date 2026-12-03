import DagSevenForcedReplay
import DagRecognize

open DagPathSquare
namespace DagSeven

section
variable {tag : DagSix.Mask→Nat} {bucket : Nat→Nat} {fuel : Nat}

/-- A successful replay on the local minima is enough for all forward graphs. -/
theorem canonical_iso_from_replay
    (tag_sound : ∀ i,tag i=tagAt i)
    (replay : ∀ m : Mask, IsFastMinimum m →
      ∃ data : Nat, verifyFactored tag bucket fuel data m=true)
    {G : Graph 7} (fw : Forward G) :
    Iso G (graph (decode bucket fuel (key G))) := by
  have reduced (m : Mask) (lo : IsFastMinimum m) :
      Iso (graph m) (graph (decode bucket fuel (key (graph m)))) := by
    obtain ⟨data,checked⟩ := replay m lo
    exact verifyFactored_sound checked lo tag_sound
  have h := fast_minima_suffice (decode bucket fuel) reduced (pack G)
  rw [unpack G fw] at h
  exact h

theorem reconstruct_forward_from_replay
    (tag_sound : ∀ i,tag i=tagAt i)
    (replay : ∀ m : Mask, IsFastMinimum m →
      ∃ data : Nat, verifyFactored tag bucket fuel data m=true)
    {G H : Graph 7} (gF : Forward G) (hF : Forward H)
    (d : SameDeck G H) : Iso G H := by
  obtain ⟨u,hu⟩ := canonical_iso_from_replay tag_sound replay gF
  rw [key_eq d] at hu
  obtain ⟨v,hv⟩ := canonical_iso_from_replay tag_sound replay hF
  refine ⟨u.trans v.symm,fun i j=>?_⟩
  rw [hu]
  simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using
    (hv (v.symm (u i)) (v.symm (u j))).symm

/-- If the finite replay succeeds, any comparison graph with the same deck
is first recognized as acyclic and then reconstructed up to isomorphism. -/
theorem reconstruct_seven_from_replay
    (tag_sound : ∀ i,tag i=tagAt i)
    (replay : ∀ m : Mask, IsFastMinimum m →
      ∃ data : Nat, verifyFactored tag bucket fuel data m=true)
    {G H : Graph 7}
    (d : SameDeck G H) (g : WellFounded (fun i j=>G i j=true)) : Iso G H := by
  have h := DagRecognize.dag_recognizable (by decide : 3≤6) d g
  obtain ⟨σ,gF⟩ := topological_numbering G g
  obtain ⟨ρ,hF⟩ := topological_numbering H h
  have d' := deck_symm_dag (deck_rename_right σ (deck_symm_dag (deck_rename_right ρ d)))
  obtain ⟨u,hu⟩ := reconstruct_forward_from_replay tag_sound replay gF hF d'
  refine ⟨σ.symm.trans (u.trans ρ),fun i j=>?_⟩
  simpa only [Equiv.trans_apply,rename,Equiv.apply_symm_apply] using hu (σ.symm i) (σ.symm j)

end

#print axioms reconstruct_seven_from_replay
end DagSeven
