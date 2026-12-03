import LapFourBoundary
import RankOneEigenShift

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem signless_lap_energy (f : V→ℝ) :
    f ⬝ᵥ (((G.degMatrix ℝ)+(G.adjMatrix ℝ)).mulVec f)=plusEnergy G f := by
  have full := four_energy_split G f
  have d : defectEnergy G f=4*(f ⬝ᵥ f)-2*(f ⬝ᵥ ((G.degMatrix ℝ).mulVec f)) := by
    rw [dotProduct_mulVec_degMatrix]
    simp only [defectEnergy,dotProduct,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [d,SimpleGraph.lapMatrix,Matrix.sub_mulVec,dotProduct_sub] at full
  rw [Matrix.add_mulVec,dotProduct_add]
  linarith only [full]

theorem lap_num_nonneg (f : V→ℝ) :
    0≤f ⬝ᵥ ((G.lapMatrix ℝ).mulVec f) := by
  simpa only [star_trivial] using (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg f

theorem signless_num_nonneg (f : V→ℝ) :
    0≤f ⬝ᵥ (((G.degMatrix ℝ)+(G.adjMatrix ℝ)).mulVec f) := by
  rw [signless_lap_energy G f]
  exact plusEnergy_nonneg G f

theorem dot_self_pos_of_ne {f : V→ℝ} (ne : f≠0) : 0<f ⬝ᵥ f := by
  have hit : ∃ i,f i≠0 := by
    by_contra! h
    exact ne (funext h)
  obtain ⟨i,hi⟩ := hit
  exact sum_pos' (fun j _=>mul_self_nonneg (f j)) ⟨i,mem_univ _,mul_self_pos.mpr hi⟩

#print axioms signless_num_nonneg
end LapComplement
