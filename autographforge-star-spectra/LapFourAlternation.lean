import LapFourBoundary

open Finset Matrix Polynomial SimpleGraph Module.End
open scoped BigOperators
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- At the endpoint 4 a Laplacian eigenvector must be supported entirely
on degree-two vertices and switch sign along every edge. -/
theorem four_action_iff (cap : ∀ i,G.degree i≤2) (f : V→ℝ) :
    (G.lapMatrix ℝ).mulVec f=(4:ℝ) • f ↔
      (∀ i j,G.Adj i j → f i+f j=0) ∧ (∀ i,G.degree i<2 → f i=0) := by
  constructor
  · intro ef
    have e := four_energy_split G f
    rw [ef,dotProduct_smul] at e
    change 4*(f ⬝ᵥ f)-4*(f ⬝ᵥ f)=_ at e
    have P := plusEnergy_nonneg G f
    have D := defectEnergy_nonneg G f cap
    have ep : plusEnergy G f=0 := by linarith
    have ed : defectEnergy G f=0 := by linarith
    have ps : (∑ i,∑ j,if G.Adj i j then (f i+f j)^2 else 0)=0 :=
      (div_eq_zero_iff.mp ep).resolve_right (by norm_num)
    have rows : ∀ i, (∑ j,if G.Adj i j then (f i+f j)^2 else 0)=0 := by
      intro i
      exact (sum_eq_zero_iff_of_nonneg (fun a _=>sum_nonneg fun b _=>by split <;> positivity)).mp ps i (mem_univ _)
    refine ⟨?_,?_⟩
    · intro i j h
      have z := (sum_eq_zero_iff_of_nonneg
        (fun k _=>by by_cases z : G.Adj i k <;> simp [z,sq_nonneg])).mp (rows i) j (mem_univ _)
      rw [if_pos h] at z
      exact mul_self_eq_zero.mp (by simpa [pow_two] using z)
    · intro i h
      have z := (sum_eq_zero_iff_of_nonneg (fun j _=>defectTerm_nonneg G f cap j)).mp ed i (mem_univ _)
      have hd : (G.degree i:ℝ)<2 := by exact_mod_cast h
      have hn : 2*(2-(G.degree i:ℝ)) ≠ 0 := (mul_pos (by norm_num) (sub_pos.mpr hd)).ne'
      exact mul_self_eq_zero.mp (by simpa [pow_two] using (mul_eq_zero.mp z).resolve_left hn)
  · rintro ⟨alt,supp⟩
    funext i
    rw [lapMatrix_mulVec_apply]
    have sum : (∑ j∈G.neighborFinset i,f j)= (G.degree i:ℝ)*(-f i) := by
      calc
        _ = ∑ j∈G.neighborFinset i, -f i :=
          sum_congr rfl fun j hj=>(by linarith only [alt i j ((G.mem_neighborFinset i j).mp hj)])
        _ = _ := by simp
    rw [sum]
    change _ = (4:ℝ)*f i
    by_cases h : G.degree i<2
    · simp [supp i h]
    · have eq : G.degree i=2 := by have z:=cap i; omega
      rw [eq]
      push_cast
      ring

theorem root_four_iff (cap : ∀ i,G.degree i≤2) :
    (G.lapMatrix ℝ).charpoly.IsRoot 4 ↔
      ∃ f : V→ℝ, f≠0 ∧
        (∀ i j,G.Adj i j → f i+f j=0) ∧ (∀ i,G.degree i<2 → f i=0) := by
  let F : Module.End ℝ (V→ℝ) := (G.lapMatrix ℝ).toLin'
  rw [←Matrix.charpoly_toLin',←hasEigenvalue_iff_isRoot_charpoly]
  change F.HasEigenvalue 4 ↔ _
  constructor
  · intro h
    obtain ⟨f,hf,ne⟩ := h.exists_hasEigenvector
    exact ⟨f,ne,(four_action_iff G cap f).mp ((mem_eigenspace_iff).mp hf)⟩
  · rintro ⟨f,ne,h⟩
    have ef : F.HasEigenvector 4 f := ⟨(mem_eigenspace_iff).mpr ((four_action_iff G cap f).mpr h),ne⟩
    exact hasEigenvalue_of_hasEigenvector ef

#print axioms root_four_iff
end LapComplement
