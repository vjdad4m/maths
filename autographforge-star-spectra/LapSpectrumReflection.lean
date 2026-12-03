import LapOrderMultiplicity

open Finset Matrix Polynomial SimpleGraph Module.End
open scoped BigOperators
namespace LapComplement
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem sum_lap_mulVec (f : V→ℝ) : ∑ i,(G.lapMatrix ℝ).mulVec f i=0 := by
  have h := Matrix.dotProduct_transpose_mulVec (A:=G.lapMatrix ℝ) (x:=fun _=>1) (y:=f)
  rw [(G.isSymm_lapMatrix (R:=ℝ)).eq,G.lapMatrix_mulVec_const_eq_zero] at h
  simpa [dotProduct] using h

theorem sum_zero_of_nonzero_lap_eigenvalue {a : ℝ} (ha : a≠0) {f : V→ℝ}
    (ef : (G.lapMatrix ℝ).mulVec f=a • f) : ∑ i,f i=0 := by
  have h := sum_lap_mulVec G f
  simp only [ef,Pi.smul_apply,smul_eq_mul,←mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left ha

variable [DecidableRel Gᶜ.Adj]

private theorem action_sum (f : V→ℝ) (z : ∑ i,f i=0) (i : V) :
    (G.lapMatrix ℝ).mulVec f i+(Gᶜ.lapMatrix ℝ).mulVec f i=(Fintype.card V:ℝ)*f i := by
  have q := congrArg (fun A : Matrix V V ℝ=>A.mulVec f) (sum_eq G)
  rw [Matrix.add_mulVec,Matrix.sub_mulVec] at q
  have e := congrFun q i
  rw [Pi.add_apply,Pi.sub_apply,Matrix.scalar_apply,Matrix.mulVec_diagonal] at e
  change _ = _ - ∑ j,(1:ℝ)*f j at e
  simpa [z] using e

/-- At every spectral value other than the two ends 0 and n, the original
and complement graphs have the same eigenvectors after reflection in n/2. -/
theorem reflect_eigenspace (a : ℝ) (ha : a≠0) (hn : a≠(Fintype.card V:ℝ)) :
    eigenspace (G.lapMatrix ℝ).toLin' a =
      eigenspace (Gᶜ.lapMatrix ℝ).toLin' ((Fintype.card V:ℝ)-a) := by
  ext f
  simp only [mem_eigenspace_iff,Matrix.toLin'_apply]
  constructor
  · intro ef
    have z := sum_zero_of_nonzero_lap_eigenvalue G ha ef
    funext i
    have h := action_sum G f z i
    rw [ef] at h
    change a*f i+_=_ at h
    change _ = ((Fintype.card V:ℝ)-a)*f i
    nlinarith only [h]
  · intro ef
    have b : (Fintype.card V:ℝ)-a ≠ 0 := sub_ne_zero.mpr hn.symm
    have z := sum_zero_of_nonzero_lap_eigenvalue Gᶜ b ef
    funext i
    have h := action_sum G f z i
    rw [ef] at h
    change _+((Fintype.card V:ℝ)-a)*f i=_ at h
    change _ = a*f i
    nlinarith only [h]

#print axioms reflect_eigenspace
end LapComplement
