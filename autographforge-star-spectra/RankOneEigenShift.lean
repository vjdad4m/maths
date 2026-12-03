import LapSpectrumSubgraphBound

open Matrix Polynomial Module.End
namespace LapComplement
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem root_iff_nonzero_vector (A : Matrix V V ℝ) (s : ℝ) :
    A.charpoly.IsRoot s ↔ ∃ z : V→ℝ, A.mulVec z=s • z ∧ z≠0 := by
  let T : Module.End ℝ (V→ℝ) := A.toLin'
  have cp : T.charpoly=A.charpoly := Matrix.charpoly_toLin' A
  constructor
  · intro r
    rw [←cp] at r
    obtain ⟨z,hz,nz⟩ := ((hasEigenvalue_iff_isRoot_charpoly T _).mpr r).exists_hasEigenvector
    exact ⟨z,mem_eigenspace_iff.mp hz,nz⟩
  · rintro ⟨z,act,nz⟩
    rw [←cp]
    exact (hasEigenvalue_iff_isRoot_charpoly T _).mp
      (hasEigenvalue_of_hasEigenvector (show T.HasEigenvector s z from ⟨mem_eigenspace_iff.mpr act,nz⟩))

theorem dot_orthogonal_of_distinct_eigen (A : Matrix V V ℝ) (sym : A.IsSymm)
    (u z : V→ℝ) {a b : ℝ} (ne : a≠b)
    (hu : A.mulVec u=a • u) (hz : A.mulVec z=b • z) :
    u ⬝ᵥ z=0 := by
  have eq := Matrix.dotProduct_transpose_mulVec A u z
  rw [sym,hu,hz,dotProduct_smul,dotProduct_smul,dotProduct_comm z u] at eq
  have k : (a-b)*(u ⬝ᵥ z)=0 := by
    change b*(u ⬝ᵥ z)=a*(u ⬝ᵥ z) at eq
    linear_combination -eq
  exact (mul_eq_zero.mp k).resolve_left (sub_ne_zero.mpr ne)

/-- A positive rank-one update along an eigenvector leaves all other
eigenvalues unchanged as a set; only the chosen eigen-direction moves. -/
theorem rank_one_preserves_greatest (A : Matrix V V ℝ) (sym : A.IsSymm)
    (u : V→ℝ) (d s : ℝ) (act : A.mulVec u=d • u)
    (move : d+(u ⬝ᵥ u)<s)
    (mx : IsGreatest {x : ℝ | A.charpoly.IsRoot x} s) :
    IsGreatest {x : ℝ | (A+vecMulVec u u).charpoly.IsRoot x} s := by
  let B := A+vecMulVec u u
  have bs : B.IsSymm := by
    exact sym.add (Matrix.IsSymm.ext (by intro i j; exact mul_comm _ _))
  have update (z : V→ℝ) : B.mulVec z=A.mulVec z+(u ⬝ᵥ z) • u := by
    exact (Matrix.add_mulVec A (vecMulVec u u) z).trans (congrArg (A.mulVec z + ·)
      (by simpa only [op_smul_eq_smul] using Matrix.vecMulVec_mulVec u u z))
  have bu : B.mulVec u=(d+(u ⬝ᵥ u)) • u := by
    rw [update,act,add_smul]
  have nonneg : 0≤u ⬝ᵥ u := by
    unfold dotProduct
    exact Finset.sum_nonneg fun i _=>mul_self_nonneg (u i)
  have bd : d<s := (le_add_of_nonneg_right nonneg).trans_lt move
  refine ⟨?_,fun a r=>?_⟩
  · change B.charpoly.IsRoot s
    obtain ⟨z,hz,nz⟩ := (root_iff_nonzero_vector A s).mp mx.1
    have q := dot_orthogonal_of_distinct_eigen A sym u z bd.ne act hz
    refine (root_iff_nonzero_vector B s).mpr ⟨z,?_,nz⟩
    rw [update,q,zero_smul,add_zero,hz]
  · by_contra! h
    obtain ⟨z,hz,nz⟩ := (root_iff_nonzero_vector B a).mp r
    have q := dot_orthogonal_of_distinct_eigen B bs u z (move.trans h).ne bu hz
    rw [update,q,zero_smul,add_zero] at hz
    exact h.not_ge (mx.2 ((root_iff_nonzero_vector A a).mpr ⟨z,hz,nz⟩))

#print axioms rank_one_preserves_greatest
end LapComplement
