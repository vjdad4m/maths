import SignlessLaplacianEnergy

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem regular_degree_is_adj_root [Nonempty V] {d : ℕ} (reg : G.IsRegularOfDegree d) :
    (G.adjMatrix ℝ).charpoly.IsRoot (d:ℝ) := by
  let f : V→ℝ := fun _=>1
  refine (root_iff_nonzero_vector (G.adjMatrix ℝ) (d:ℝ)).mpr ⟨f,?_,?_⟩
  · funext i
    rw [adjMatrix_mulVec_apply]
    change (∑ _j∈G.neighborFinset i,(1:ℝ))=(d:ℝ)*1
    rw [Finset.sum_const,card_neighborFinset_eq_degree,reg i,nsmul_eq_mul]
  · intro h
    obtain ⟨i⟩ := ‹Nonempty V›
    have q := congrFun h i
    change (1:ℝ)=0 at q
    norm_num at q

#print axioms regular_degree_is_adj_root
end LapComplement
