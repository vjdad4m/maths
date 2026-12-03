import QuarticMatrix41
import QuarticStep1
import QuarticStep2
import QuarticStep3
import QuarticStep4
import RankOneEigenShift

open Finset Matrix Polynomial SimpleGraph
namespace Quartic41
open LapComplement
set_option linter.unusedSimpArgs false

theorem quartic_deg_action (x : V→ℝ) :
    (graph.degMatrix ℝ).mulVec x=(10:ℝ) • x := by
  funext i
  rw [degMatrix_mulVec_apply,regular i]
  rfl

theorem lap_root_equation {a : ℝ} (ar : (graph.lapMatrix ℝ).charpoly.IsRoot a) :
    let b := 15-a;
    -b^5+34*b^4-405*b^3+2057*b^2-3886*b+465=0 := by
  let b := 15-a
  change -b^5+34*b^4-405*b^3+2057*b^2-3886*b+465=0
  obtain ⟨x,act,nx⟩ := (root_iff_nonzero_vector _ _).mp ar
  have adj : (graph.adjMatrix ℝ).mulVec x=(10-a) • x := by
    rw [SimpleGraph.lapMatrix,sub_mulVec,quartic_deg_action] at act
    calc
      _ = (10:ℝ) • x-((10:ℝ) • x-(graph.adjMatrix ℝ).mulVec x) := (sub_sub_cancel _ _).symm
      _ = (10-a) • x := by rw [act,sub_smul]
  have h0 : (rowMatrix 0).mulVec x=b^0 • x := by rw [row_zero_eq,one_mulVec,pow_zero,one_smul]
  have h1 : (rowMatrix 1).mulVec x=b • x := by
    have e := row_shifted_action x (10-a) adj
    rw [show (5:ℝ)+(10-a)=b by dsimp [b]; ring] at e
    exact e
  have h1p : (rowMatrix 1).mulVec x=b^1 • x := by simpa only [pow_one] using h1
  have h2 := row_step_action step1 h1 h1p
  have h3 := row_step_action step2 h1 h2
  have h4 := row_step_action step3 h1 h3
  have h5 := row_step_action step4 h1 h4
  have q := congrArg (fun M : Matrix V V ℝ=>M.mulVec x) row_zero_polynomial
  simp only [add_mulVec,sub_mulVec,neg_mulVec,smul_mulVec,h0,h1,h2,h3,h4,h5,zero_mulVec] at q
  have ex : ∃ i,x i≠0 := by
    by_contra! p
    exact nx (funext p)
  obtain ⟨i,hi⟩ := ex
  have qc := congrFun q i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,Pi.zero_apply,
    smul_eq_mul,pow_zero,one_mul] at qc
  have prod : (-b^5+34*b^4-405*b^3+2057*b^2-3886*b+465)*x i=0 := by
    linear_combination qc
  exact (mul_eq_zero.mp prod).resolve_right hi

#print axioms lap_root_equation
end Quartic41
