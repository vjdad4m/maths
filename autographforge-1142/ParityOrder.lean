import ParitySegments
import ProperDrawing
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Set.Finite.Lattice

namespace ParitySegments
noncomputable section
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open PlanarCertificates Set
open CubicAttachment

def orderTerm (a b : P) : F := if a.1<b.1 then 1 else 0

theorem order_swap (a b : P) (h : a.1≠b.1) : orderTerm a b+orderTerm b a=1 := by
  rcases lt_or_gt_of_ne h with ab|ba
  · simp [orderTerm,ab,not_lt_of_ge ab.le]
  · simp [orderTerm,ba,not_lt_of_ge ba.le]

theorem inter_order (a b x : P) (ax : a.1≠x.1) (bx : b.1≠x.1) :
    inter a b x=orderTerm a x+orderTerm b x := by
  rw [inter,orderTerm,orderTerm]
  rcases lt_or_gt_of_ne ax with A|A <;> rcases lt_or_gt_of_ne bx with B|B
  · have K : ¬ Between a.1 b.1 x.1 := fun e=> (not_lt_of_ge (max_le A.le B.le)) e.2
    simpa [A,B,K] using (show (0:F)=1+1 by decide)
  · have K : Between a.1 b.1 x.1 := ⟨(min_le_left _ _).trans_lt A,B.trans_le (le_max_right _ _)⟩
    simp [A,not_lt_of_ge B.le,K]
  · have K : Between a.1 b.1 x.1 := ⟨(min_le_right _ _).trans_lt B,A.trans_le (le_max_left _ _)⟩
    simp [not_lt_of_ge A.le,B,K]
  · have K : ¬ Between a.1 b.1 x.1 := fun e=> (not_lt_of_ge (le_min A.le B.le)) e.1
    simp [not_lt_of_ge A.le,not_lt_of_ge B.le,K]

private def shear (t : ℝ) (x : P) : P := (x.1+t*x.2,x.2)

private theorem unshear (t : ℝ) (x : P) : shear (-t) (shear t x)=x := by
  apply Prod.ext <;> simp [shear]

private theorem unshear_segment (t : ℝ) (a b x : P) :
    Segment (shear t a) (shear t b) x → Segment a b (shear (-t) x) := by
  rintro ⟨u,lo,hi,rfl⟩
  refine ⟨u,lo,hi,?_⟩
  change shear (-t) ((1-u)*(shear t a).1+u*(shear t b).1,(1-u)*(shear t a).2+u*(shear t b).2) =
    ((1-u)*a.1+u*b.1,(1-u)*a.2+u*b.2)
  apply Prod.ext <;> simp [shear] <;> ring

theorem drawing_distinct_x {V : Type*} [Fintype V] (G : SimpleGraph V)
    (n : 3≤Fintype.card V) (planar : PlanarTheorem.HasIndependentEdgeDrawing G) :
    ∃ p : V→P,Function.Injective (fun i=>(p i).1) ∧ PlanarPerturbation.Independent G p := by
  classical
  obtain ⟨p,inj,indep,_,_⟩ := ProperDrawing.improve G n planar
  let bad (s : V×V) : Set ℝ :=
    if (p s.1).2=(p s.2).2 then ∅
    else {((p s.2).1-(p s.1).1)/((p s.1).2-(p s.2).2)}
  have finite : (⋃ s,bad s).Finite := by
    apply Set.finite_iUnion
    intro s
    unfold bad
    split <;> simp
  obtain ⟨t,_,ht⟩ := (Set.infinite_univ : (Set.univ : Set ℝ).Infinite).exists_notMem_finite finite
  refine ⟨fun i=>shear t (p i),?_,?_⟩
  · intro a b eq
    by_cases yy : (p a).2=(p b).2
    · apply inj
      change (p a).1+t*(p a).2=(p b).1+t*(p b).2 at eq
      exact Prod.ext (by rw [yy] at eq; linarith) yy
    · exfalso
      apply ht
      refine mem_iUnion.mpr ⟨(a,b),?_⟩
      change t∈bad (a,b)
      simp only [bad,if_neg yy,Set.mem_singleton_iff]
      apply (eq_div_iff (sub_ne_zero.mpr yy)).mpr
      change (p a).1+t*(p a).2=(p b).1+t*(p b).2 at eq
      linarith
  · intro a b c d ab cd ac ad bc bd bad
    obtain ⟨x,xe,ye⟩ := bad
    exact indep _ _ _ _ ab cd ac ad bc bd
      ⟨shear (-t) x,unshear_segment t _ _ _ xe,unshear_segment t _ _ _ ye⟩

#print axioms drawing_distinct_x
end
end ParitySegments
