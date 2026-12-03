import LapFourEnergy
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

open Finset Matrix Polynomial SimpleGraph Module.End
open scoped BigOperators
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem plusEnergy_nonneg (f : V→ℝ) : 0≤plusEnergy G f := by
  apply div_nonneg
  · exact sum_nonneg fun i _=>sum_nonneg fun j _=>by split <;> positivity
  · norm_num

theorem defectTerm_nonneg (f : V→ℝ) (cap : ∀ i, G.degree i≤2) (i : V) :
    0≤2*(2-(G.degree i:ℝ))*(f i)^2 := by
  have t : (G.degree i:ℝ)≤2 := by exact_mod_cast cap i
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr t)) (sq_nonneg _)

theorem defectEnergy_nonneg (f : V→ℝ) (cap : ∀ i, G.degree i≤2) : 0≤defectEnergy G f :=
  sum_nonneg fun i _ => defectTerm_nonneg G f cap i

theorem lapRoot_le_four (cap : ∀ i,G.degree i≤2) (a : ℝ)
    (root : (G.lapMatrix ℝ).charpoly.IsRoot a) : a≤4 := by
  let F : Module.End ℝ (V→ℝ) := (G.lapMatrix ℝ).toLin'
  have r : F.charpoly.IsRoot a := by simpa only [F,Matrix.charpoly_toLin'] using root
  obtain ⟨f,hf,ne⟩ := ((hasEigenvalue_iff_isRoot_charpoly F _).mpr r).exists_hasEigenvector
  have ef : (G.lapMatrix ℝ).mulVec f=a • f := (mem_eigenspace_iff).mp hf
  have h := four_energy_split G f
  rw [ef,dotProduct_smul] at h
  change 4*(f ⬝ᵥ f)-a*(f ⬝ᵥ f)=_ at h
  have some : ∃ i,f i≠0 := by
    by_contra! p
    exact ne (funext p)
  obtain ⟨i,hi⟩ := some
  have pos : 0 < f ⬝ᵥ f := by
    unfold dotProduct
    exact sum_pos' (fun j _=>mul_self_nonneg (f j)) ⟨i,mem_univ _,mul_self_pos.mpr hi⟩
  have z : 0≤(4-a)*(f ⬝ᵥ f) := by
    nlinarith only [h,plusEnergy_nonneg G f,defectEnergy_nonneg G f cap]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left z pos)

#print axioms lapRoot_le_four
end LapComplement
