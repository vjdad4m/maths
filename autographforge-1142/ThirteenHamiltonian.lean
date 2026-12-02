import ThirteenModels
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-! Hamiltonian certificates for all eleven explicit planar thirteen-port witnesses. -/
namespace CubicAttachment.ThirteenPort
open SimpleGraph
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private def w0 : (model 0).Walk 12 12 :=
  .cons (v := 0) (by decide) <|
  .cons (v := 2) (by decide) <|
  .cons (v := 4) (by decide) <|
  .cons (v := 9) (by decide) <|
  .cons (v := 7) (by decide) <|
  .cons (v := 8) (by decide) <|
  .cons (v := 3) (by decide) <|
  .cons (v := 11) (by decide) <|
  .cons (v := 6) (by decide) <|
  .cons (v := 10) (by decide) <|
  .cons (v := 5) (by decide) <|
  .cons (v := 1) (by decide) <|
  .cons (v := 12) (by decide) <|
  .nil

private theorem h0 : w0.IsHamiltonianCycle := by
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq, Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨⟨by decide, ?_, by decide⟩, by decide⟩
  intro e
  cases e

private def w1 : (model 1).Walk 12 12 :=
  .cons (v := 0) (by decide) <|
  .cons (v := 2) (by decide) <|
  .cons (v := 4) (by decide) <|
  .cons (v := 9) (by decide) <|
  .cons (v := 6) (by decide) <|
  .cons (v := 8) (by decide) <|
  .cons (v := 3) (by decide) <|
  .cons (v := 11) (by decide) <|
  .cons (v := 7) (by decide) <|
  .cons (v := 10) (by decide) <|
  .cons (v := 5) (by decide) <|
  .cons (v := 1) (by decide) <|
  .cons (v := 12) (by decide) <|
  .nil

private theorem h1 : w1.IsHamiltonianCycle := by
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq, Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨⟨by decide, ?_, by decide⟩, by decide⟩
  intro e
  cases e

private def w2 : (model 2).Walk 12 12 :=
  .cons (v := 0) (by decide) <|
  .cons (v := 2) (by decide) <|
  .cons (v := 4) (by decide) <|
  .cons (v := 10) (by decide) <|
  .cons (v := 8) (by decide) <|
  .cons (v := 6) (by decide) <|
  .cons (v := 7) (by decide) <|
  .cons (v := 11) (by decide) <|
  .cons (v := 9) (by decide) <|
  .cons (v := 3) (by decide) <|
  .cons (v := 5) (by decide) <|
  .cons (v := 1) (by decide) <|
  .cons (v := 12) (by decide) <|
  .nil

private theorem h2 : w2.IsHamiltonianCycle := by
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq, Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨⟨by decide, ?_, by decide⟩, by decide⟩
  intro e
  cases e

private def w3 : (model 3).Walk 12 12 :=
  .cons (v := 0) (by decide) <|
  .cons (v := 2) (by decide) <|
  .cons (v := 4) (by decide) <|
  .cons (v := 10) (by decide) <|
  .cons (v := 11) (by decide) <|
  .cons (v := 7) (by decide) <|
  .cons (v := 6) (by decide) <|
  .cons (v := 8) (by decide) <|
  .cons (v := 9) (by decide) <|
  .cons (v := 3) (by decide) <|
  .cons (v := 5) (by decide) <|
  .cons (v := 1) (by decide) <|
  .cons (v := 12) (by decide) <|
  .nil

private theorem h3 : w3.IsHamiltonianCycle := by
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq, Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨⟨by decide, ?_, by decide⟩, by decide⟩
  intro e
  cases e

private def w4 : (model 4).Walk 12 12 :=
  .cons (v := 0) (by decide) <|
  .cons (v := 2) (by decide) <|
  .cons (v := 4) (by decide) <|
  .cons (v := 11) (by decide) <|
  .cons (v := 7) (by decide) <|
  .cons (v := 6) (by decide) <|
  .cons (v := 9) (by decide) <|
  .cons (v := 3) (by decide) <|
  .cons (v := 8) (by decide) <|
  .cons (v := 10) (by decide) <|
  .cons (v := 5) (by decide) <|
  .cons (v := 1) (by decide) <|
  .cons (v := 12) (by decide) <|
  .nil

private theorem h4 : w4.IsHamiltonianCycle := by
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq, Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨⟨by decide, ?_, by decide⟩, by decide⟩
  intro e
  cases e

private def w5 : (model 5).Walk 12 12 :=
  .cons (v := 0) (by decide) <|
  .cons (v := 2) (by decide) <|
  .cons (v := 8) (by decide) <|
  .cons (v := 3) (by decide) <|
  .cons (v := 10) (by decide) <|
  .cons (v := 5) (by decide) <|
  .cons (v := 11) (by decide) <|
  .cons (v := 7) (by decide) <|
  .cons (v := 6) (by decide) <|
  .cons (v := 9) (by decide) <|
  .cons (v := 4) (by decide) <|
  .cons (v := 1) (by decide) <|
  .cons (v := 12) (by decide) <|
  .nil

private theorem h5 : w5.IsHamiltonianCycle := by
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq, Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨⟨by decide, ?_, by decide⟩, by decide⟩
  intro e
  cases e

private def w6 : (model 6).Walk 12 12 :=
  .cons (v := 0) (by decide) <|
  .cons (v := 2) (by decide) <|
  .cons (v := 5) (by decide) <|
  .cons (v := 11) (by decide) <|
  .cons (v := 7) (by decide) <|
  .cons (v := 6) (by decide) <|
  .cons (v := 9) (by decide) <|
  .cons (v := 3) (by decide) <|
  .cons (v := 8) (by decide) <|
  .cons (v := 10) (by decide) <|
  .cons (v := 4) (by decide) <|
  .cons (v := 1) (by decide) <|
  .cons (v := 12) (by decide) <|
  .nil

private theorem h6 : w6.IsHamiltonianCycle := by
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq, Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨⟨by decide, ?_, by decide⟩, by decide⟩
  intro e
  cases e

private def w7 : (model 7).Walk 12 12 :=
  .cons (v := 0) (by decide) <|
  .cons (v := 2) (by decide) <|
  .cons (v := 5) (by decide) <|
  .cons (v := 10) (by decide) <|
  .cons (v := 7) (by decide) <|
  .cons (v := 11) (by decide) <|
  .cons (v := 9) (by decide) <|
  .cons (v := 6) (by decide) <|
  .cons (v := 8) (by decide) <|
  .cons (v := 3) (by decide) <|
  .cons (v := 4) (by decide) <|
  .cons (v := 1) (by decide) <|
  .cons (v := 12) (by decide) <|
  .nil

private theorem h7 : w7.IsHamiltonianCycle := by
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq, Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨⟨by decide, ?_, by decide⟩, by decide⟩
  intro e
  cases e

private def w8 : (model 8).Walk 12 12 :=
  .cons (v := 0) (by decide) <|
  .cons (v := 2) (by decide) <|
  .cons (v := 5) (by decide) <|
  .cons (v := 10) (by decide) <|
  .cons (v := 8) (by decide) <|
  .cons (v := 3) (by decide) <|
  .cons (v := 9) (by decide) <|
  .cons (v := 6) (by decide) <|
  .cons (v := 7) (by decide) <|
  .cons (v := 11) (by decide) <|
  .cons (v := 4) (by decide) <|
  .cons (v := 1) (by decide) <|
  .cons (v := 12) (by decide) <|
  .nil

private theorem h8 : w8.IsHamiltonianCycle := by
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq, Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨⟨by decide, ?_, by decide⟩, by decide⟩
  intro e
  cases e

private def w9 : (model 9).Walk 12 12 :=
  .cons (v := 0) (by decide) <|
  .cons (v := 2) (by decide) <|
  .cons (v := 5) (by decide) <|
  .cons (v := 11) (by decide) <|
  .cons (v := 7) (by decide) <|
  .cons (v := 6) (by decide) <|
  .cons (v := 10) (by decide) <|
  .cons (v := 3) (by decide) <|
  .cons (v := 8) (by decide) <|
  .cons (v := 9) (by decide) <|
  .cons (v := 4) (by decide) <|
  .cons (v := 1) (by decide) <|
  .cons (v := 12) (by decide) <|
  .nil

private theorem h9 : w9.IsHamiltonianCycle := by
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq, Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨⟨by decide, ?_, by decide⟩, by decide⟩
  intro e
  cases e

private def w10 : (model 10).Walk 12 12 :=
  .cons (v := 0) (by decide) <|
  .cons (v := 2) (by decide) <|
  .cons (v := 4) (by decide) <|
  .cons (v := 5) (by decide) <|
  .cons (v := 10) (by decide) <|
  .cons (v := 7) (by decide) <|
  .cons (v := 11) (by decide) <|
  .cons (v := 9) (by decide) <|
  .cons (v := 6) (by decide) <|
  .cons (v := 8) (by decide) <|
  .cons (v := 3) (by decide) <|
  .cons (v := 1) (by decide) <|
  .cons (v := 12) (by decide) <|
  .nil

private theorem h10 : w10.IsHamiltonianCycle := by
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq, Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨⟨by decide, ?_, by decide⟩, by decide⟩
  intro e
  cases e

theorem model_hamiltonian_at_port (m : Model) :
    ∃ w : (model m).Walk 12 12, w.IsHamiltonianCycle := by
  fin_cases m
  · exact ⟨w0,h0⟩
  · exact ⟨w1,h1⟩
  · exact ⟨w2,h2⟩
  · exact ⟨w3,h3⟩
  · exact ⟨w4,h4⟩
  · exact ⟨w5,h5⟩
  · exact ⟨w6,h6⟩
  · exact ⟨w7,h7⟩
  · exact ⟨w8,h8⟩
  · exact ⟨w9,h9⟩
  · exact ⟨w10,h10⟩

theorem model_hamiltonian (m : Model) : (model m).IsHamiltonian := by
  intro _
  obtain ⟨w, hw⟩ := model_hamiltonian_at_port m
  exact ⟨12,w,hw⟩

#print axioms model_hamiltonian_at_port
#print axioms model_hamiltonian
end CubicAttachment.ThirteenPort
