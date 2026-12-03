import LapRayleighSubgraph

open Finset Matrix Polynomial SimpleGraph Module.End
open scoped BigOperators
namespace LapComplement
set_option linter.unusedSimpArgs false
variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
variable (H : SimpleGraph U) (G : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel G.Adj]

theorem subgraph_root_le_bound (e : U ↪ V)
    (edges : ∀ i j,H.Adj i j → G.Adj (e i) (e j)) (s : ℝ)
    (bound : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤s) (a : ℝ)
    (r : (H.lapMatrix ℝ).charpoly.IsRoot a) : a≤s := by
  let F : Module.End ℝ (U→ℝ) := (H.lapMatrix ℝ).toLin'
  have r' : F.charpoly.IsRoot a := by simpa only [F,Matrix.charpoly_toLin'] using r
  obtain ⟨f,hf,ne⟩ := ((hasEigenvalue_iff_isRoot_charpoly F _).mpr r').exists_hasEigenvector
  have ef : (H.lapMatrix ℝ).mulVec f=a • f := (mem_eigenspace_iff).mp hf
  have h := rayleigh_bound_subgraph H G e edges s bound f
  rw [ef,dotProduct_smul] at h
  change a*(f ⬝ᵥ f) ≤ s*(f ⬝ᵥ f) at h
  have some : ∃ i,f i≠0 := by
    by_contra! p
    exact ne (funext p)
  obtain ⟨i,hi⟩ := some
  have pos : 0 < f ⬝ᵥ f := by
    unfold dotProduct
    exact sum_pos' (fun j _=>mul_self_nonneg (f j)) ⟨i,mem_univ _,mul_self_pos.mpr hi⟩
  exact le_of_mul_le_mul_right h pos

#print axioms subgraph_root_le_bound
end LapComplement
