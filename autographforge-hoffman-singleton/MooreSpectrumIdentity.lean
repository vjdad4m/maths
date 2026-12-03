import RegularAdjRoot

open Finset Matrix Polynomial SimpleGraph
namespace HoffmanSingleton
open LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

def ones : Matrix V V ℝ := Matrix.of (fun _ _=>1)

theorem ones_mulVec_zero (z : V→ℝ) (zero : ∑ i,z i=0) :
    (ones : Matrix V V ℝ).mulVec z=0 := by
  funext i
  simp only [ones,Matrix.mulVec,dotProduct,Matrix.of_apply,one_mul,zero,Pi.zero_apply]

theorem moore_root_equation (A : Matrix V V ℝ) (k a : ℝ)
    (sym : A.IsSymm) (const : ∀ i,(A.mulVec (fun _=>1)) i=k)
    (poly : A*A+A=(k-1) • (1 : Matrix V V ℝ)+ones)
    (rt : A.charpoly.IsRoot a) : a=k ∨ a^2+a=k-1 := by
  by_cases eq : a=k
  · exact Or.inl eq
  · right
    obtain ⟨z,az,nz⟩ := (root_iff_nonzero_vector A a).mp rt
    let u : V→ℝ := fun _=>1
    have ku : A.mulVec u=k • u := by
      funext i
      change A.mulVec (fun _=>1) i=k*1
      rw [const,mul_one]
    have orth := dot_orthogonal_of_distinct_eigen A sym u z (Ne.symm eq) ku az
    have zs : ∑ i,z i=0 := by simpa only [u,dotProduct,one_mul] using orth
    have h := congrArg (fun M : Matrix V V ℝ=>M.mulVec z) poly
    change (A*A+A).mulVec z=((k-1) • (1 : Matrix V V ℝ)+ones).mulVec z at h
    rw [add_mulVec,←mulVec_mulVec,az,mulVec_smul,az,add_mulVec,smul_mulVec,one_mulVec,
        ones_mulVec_zero z zs,add_zero] at h
    have hit : ∃ i,z i≠0 := by
      by_contra! h
      exact nz (funext h)
    obtain ⟨i,hi⟩ := hit
    have h' := congrFun h i
    change a*(a*z i)+a*z i=(k-1)*z i at h'
    apply mul_right_cancel₀ hi
    linear_combination h'

#print axioms moore_root_equation
end HoffmanSingleton
