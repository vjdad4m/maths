import CardinalityBadTracePairing

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

def completionFiber (F : Finset (Finset V)) (U B : Finset V) : Finset (Finset V) :=
  F.filter (fun A => A∪U=B)

def blockDeficit (U A : Finset V) : ℤ := max 0 (-memberBlockScore U A)

/-- Completing the anchor partitions the total score into outside
fibers, without assuming the family is a Cartesian product. -/
theorem sum_memberBlockScore_by_completions
    (F : Finset (Finset V)) (U : Finset V) :
    (∑ x∈U,score F x)=
      ∑ B∈F.image (fun A => A∪U),∑ A∈completionFiber F U B,memberBlockScore U A := by
  classical
  unfold score completionFiber
  rw [sum_comm]
  change (∑ A∈F, memberBlockScore U A)=_
  symm
  exact sum_fiberwise_of_maps_to (fun _ a => mem_image_of_mem _ a) _

private theorem completion_funds_fiber
    (F : Finset (Finset V)) (U B : Finset V) (uF : U∈F)
    (cl : ∀ A∈F,∀ D∈F,A∪D∈F)
    (b : B∈F.image (fun A => A∪U))
    (budget : (∑ A∈completionFiber F U B,blockDeficit U A)≤memberBlockScore U B) :
    0≤∑ A∈completionFiber F U B,memberBlockScore U A := by
  classical
  obtain ⟨A,aF,eq⟩ := mem_image.mp b
  have bf : B∈F := eq ▸ cl A aF U uF
  have uB : U⊆B := eq ▸ subset_union_right
  let S := completionFiber F U B
  have bS : B∈S := mem_filter.mpr ⟨bf,union_eq_left.mpr uB⟩
  have pos : 0≤memberBlockScore U B := by
    unfold memberBlockScore
    apply sum_nonneg
    intro x xu
    simp [contribution,uB xu]
  have zero : blockDeficit U B=0 := by
    unfold blockDeficit
    exact max_eq_left (by omega)
  have ho : -(∑ A∈S.erase B,blockDeficit U A)≤∑ A∈S.erase B,memberBlockScore U A := by
    rw [←sum_neg_distrib]
    apply sum_le_sum
    intro A _
    unfold blockDeficit
    have c := le_max_right (0:ℤ) (-memberBlockScore U A)
    omega
  change (∑ A∈S,blockDeficit U A)≤memberBlockScore U B at budget
  rw [←sum_erase_add _ _ bS,zero,add_zero] at budget
  change 0≤∑ A∈S,memberBlockScore U A
  rw [←sum_erase_add _ _ bS]
  omega

/-- A completion can pay for several negative members in the same
outside fiber. If every completion covers the sum of their deficits,
one point of the anchor is a weighted witness. -/
theorem cardinalityWeighted_completion_budgets
    (F : Finset (Finset V)) (U : Finset V) (uF : U∈F) (uN : U.Nonempty)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F)
    (funds : ∀ B∈F.image (fun A => A∪U),
      (∑ A∈completionFiber F U B,blockDeficit U A)≤memberBlockScore U B) :
    ∃ x∈U,0≤score F x := by
  classical
  have total : 0≤∑ x∈U,score F x := by
    rw [sum_memberBlockScore_by_completions]
    exact sum_nonneg (fun B b => completion_funds_fiber F U B uF cl b (funds B b))
  by_contra! none
  exact (not_lt_of_ge total) (sum_neg (fun x xu => none x xu) uN)

/-- If all scores on a member are negative, one of its outside fibers
already has strictly negative total block score. -/
theorem counterexample_has_negative_completion_fiber
    (F : Finset (Finset V)) (U : Finset V) (uN : U.Nonempty)
    (none : ∀ x∈U,score F x<0) :
    ∃ B∈F.image (fun A => A∪U),
      (∑ A∈completionFiber F U B,memberBlockScore U A)<0 := by
  classical
  by_contra! all
  have h := sum_neg (fun x xu => none x xu) uN
  rw [sum_memberBlockScore_by_completions] at h
  exact (not_lt_of_ge (sum_nonneg fun B b => all B b)) h

#print axioms sum_memberBlockScore_by_completions
#print axioms cardinalityWeighted_completion_budgets
#print axioms counterexample_has_negative_completion_fiber
end UnionClosedBoundary
