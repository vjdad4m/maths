import CardinalityMajorityTraces

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Completing a member by union with the anchor pays for each
individual negative coordinate on that anchor. -/
theorem memberBlockScore_complete_pair (U A : Finset V) :
    0≤memberBlockScore U A+memberBlockScore U (A∪U) := by
  classical
  unfold memberBlockScore
  rw [←sum_add_distrib]
  apply sum_nonneg
  intro x xU
  have full : x∈A∪U := mem_union_right _ xU
  by_cases small : x∈A
  · simp [contribution,small,full]; omega
  have proper : A⊂A∪U := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left,?_⟩
    intro e
    exact small (e.symm ▸ full)
  have h := card_lt_card proper
  simp [contribution,small,full]
  omega

private theorem memberBlockScore_complete_nonnegative (U A : Finset V) :
    0≤memberBlockScore U (A∪U) := by
  unfold memberBlockScore
  apply sum_nonneg
  intro x u
  simp [contribution,mem_union_right _ u]

/-- If distinct negative members have distinct completions by an
anchor, the completion pairing gives a weighted witness. Members with
small nonempty traces are allowed. -/
theorem cardinalityWeighted_distinct_bad_completions
    (F : Finset (Finset V)) (U : Finset V) (uF : U∈F) (uN : U.Nonempty)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F)
    (injectiveBad : ∀ A∈F,∀ B∈F,memberBlockScore U A<0 →
      memberBlockScore U B<0 → A∪U=B∪U → A=B) :
    ∃ x∈U,0≤score F x := by
  classical
  let D := F.filter (fun A => memberBlockScore U A<0)
  let T := F.filter (fun A => ¬memberBlockScore U A<0)
  let L := D.image (fun A => A∪U)
  have sub : L⊆T := by
    intro A a
    obtain ⟨B,b,rfl⟩ := mem_image.mp a
    exact mem_filter.mpr ⟨cl B (mem_filter.mp b).1 U uF,
      not_lt_of_ge (memberBlockScore_complete_nonnegative U B)⟩
  have inj : Set.InjOn (fun A : Finset V => A∪U) (↑D : Set (Finset V)) := by
    intro A a B b eq
    exact injectiveBad A (mem_filter.mp a).1 B (mem_filter.mp b).1
      (mem_filter.mp a).2 (mem_filter.mp b).2 eq
  have leftOver : (∑ A∈L,memberBlockScore U A)≤∑ A∈T,memberBlockScore U A :=
    sum_le_sum_of_subset_of_nonneg sub (fun A a _ => le_of_not_gt (mem_filter.mp a).2)
  have paired : 0≤(∑ A∈D,memberBlockScore U A)+(∑ A∈L,memberBlockScore U A) := by
    unfold L
    rw [sum_image inj,←sum_add_distrib]
    exact sum_nonneg (fun A _ => memberBlockScore_complete_pair U A)
  have split : (∑ A∈D,memberBlockScore U A)+(∑ A∈T,memberBlockScore U A)=
      ∑ A∈F,memberBlockScore U A := sum_filter_add_sum_filter_not F _ _
  have total : 0≤∑ x∈U,score F x := by
    unfold score
    rw [sum_comm]
    change 0≤∑ A∈F,memberBlockScore U A
    rw [←split]
    omega
  by_contra! neg
  exact (not_lt_of_ge total) (sum_neg (fun x xu => neg x xu) uN)

/-- Any counterexample has, over every nonempty member anchor, two
distinct negative members with the same outside footprint. -/
theorem counterexample_has_bad_trace_collision
    (F : Finset (Finset V)) (U : Finset V) (uF : U∈F) (uN : U.Nonempty)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F) (no : ∀ x∈U,score F x<0) :
    ∃ A∈F, ∃ B∈F, A≠B ∧ A\U=B\U ∧
      memberBlockScore U A<0 ∧ memberBlockScore U B<0 := by
  classical
  by_contra! noCollision
  have injectiveBad (A : Finset V) (aF : A∈F) (B : Finset V) (bF : B∈F)
      (aBad : memberBlockScore U A<0) (bBad : memberBlockScore U B<0)
      (same : A∪U=B∪U) : A=B := by
    by_contra! ne
    have outside (C : Finset V) : (C∪U)\U=C\U := by
      ext x
      simp only [mem_sdiff,mem_union]
      tauto
    have e : A\U=B\U := by rw [←outside A,←outside B,same]
    exact (not_le_of_gt bBad) (noCollision A aF B bF ne e aBad)
  obtain ⟨x,xU,ge⟩ := cardinalityWeighted_distinct_bad_completions F U uF uN cl injectiveBad
  exact (not_le_of_gt (no x xU)) ge

#print axioms memberBlockScore_complete_pair
#print axioms cardinalityWeighted_distinct_bad_completions
#print axioms counterexample_has_bad_trace_collision
end UnionClosedBoundary
