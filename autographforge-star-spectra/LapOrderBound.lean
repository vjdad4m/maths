import LapComplement
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Tactic

open Finset SimpleGraph Matrix Polynomial Module.End
open scoped BigOperators
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1700000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]

/-- No Laplacian eigenvalue of a simple graph exceeds its order. -/
theorem root_le_order {a : ℝ} (h : (G.lapMatrix ℝ).charpoly.IsRoot a) :
    a≤(Fintype.card V:ℝ) := by
  let F := (G.lapMatrix ℝ).toLin'
  have h' : F.charpoly.IsRoot a := by simpa only [F,Matrix.charpoly_toLin'] using h
  obtain ⟨f,hf,ne⟩ := ((hasEigenvalue_iff_isRoot_charpoly F a).mpr h').exists_hasEigenvector
  have ef : (G.lapMatrix ℝ).mulVec f=a • f := (mem_eigenspace_iff).mp hf
  have q := congrArg (fun A : Matrix V V ℝ=>A.mulVec f) (sum_eq G)
  rw [Matrix.add_mulVec,ef,Matrix.sub_mulVec] at q
  let n : ℝ := Fintype.card V
  let s : ℝ := ∑ i,f i
  have bar (i : V) : (Gᶜ.lapMatrix ℝ).mulVec f i=(n-a)*f i-s := by
    have e := congrFun q i
    rw [Pi.add_apply,Pi.sub_apply,Matrix.scalar_apply,Matrix.mulVec_diagonal] at e
    change a*f i+(Gᶜ.lapMatrix ℝ).mulVec f i =
      n*f i-(∑ j,(1:ℝ)*f j) at e
    simp only [one_mul] at e
    dsimp [s]
    nlinarith only [e]
  have ps := (Gᶜ.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg f
  simp only [star_trivial,dotProduct,bar,mul_sub,sum_sub_distrib] at ps
  have scale : (∑ i,f i*((n-a)*f i))=(n-a)*(∑ i,(f i)^2) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  have sq : (∑ i,f i*s)=s^2 := by rw [←sum_mul,pow_two]
  rw [scale,sq] at ps
  have nonzero : ∃ i,f i≠0 := by
    by_contra! t
    exact ne (funext t)
  obtain ⟨i,hi⟩ := nonzero
  have weight : 0<∑ j,(f j)^2 := by
    refine sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
  have v : 0≤(n-a)*(∑ i,(f i)^2) := by linarith [sq_nonneg s]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left v weight)

#print axioms root_le_order
end LapComplement
