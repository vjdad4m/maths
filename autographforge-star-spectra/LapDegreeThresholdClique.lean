import LapDegreeThreshold

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2600000
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- AutoGraphForge physical row 5025. -/
theorem row5025 (h : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a<4) :
    G.CliqueFree 4 ∧ ClawFreeTree.ClawFree G := by
  refine ⟨?_,(row5029 G h).2⟩
  intro S hs
  have ne : S.Nonempty := card_pos.mp (by rw [hs.card_eq]; decide)
  obtain ⟨c,hc⟩ := ne
  have sub : S.erase c⊆G.neighborFinset c := by
    intro v hv
    obtain ⟨hvc,hv⟩ := mem_erase.mp hv
    exact (G.mem_neighborFinset c v).mpr (hs.isClique hc hv hvc.symm)
  have e : (S.erase c).card=3 := by rw [card_erase_of_mem hc,hs.card_eq]
  have p := card_le_card sub
  rw [e,card_neighborFinset_eq_degree] at p
  have q := degree_le_two_of_lap_lt_four G h c
  omega

#print axioms row5025
end LapComplement
