import CardinalityGeneratedSharedPoint
import CardinalityThreeGateFiberObstructions

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem product_trace_eq
    (E M : Finset (Finset V)) (T R : Finset V) (internal : ∀ A∈M,A⊆T) :
    pointTraceFamily (disjointFamilyProduct E M) T R =
      disjointFamilyProduct (pointTraceFamily E T R) M := by
  classical
  have pieces (A B : Finset V) (b : B∈M) :
      (A∪B)\T=A\T ∧ (A∪B)∩T=(A∩T)∪B := by
    constructor
    · ext x
      simp only [mem_sdiff,mem_union]
      have h : x∈B→x∈T := fun xb => internal B b xb
      tauto
    · ext x
      simp only [mem_inter,mem_union]
      have h : x∈B→x∈T := fun xb => internal B b xb
      tauto
  ext P
  constructor
  · intro p
    obtain ⟨S,s,eq⟩ := mem_image.mp p
    obtain ⟨sF,r⟩ := mem_filter.mp s
    obtain ⟨A,a,B,b,h⟩ := mem_familyUnionProduct.mp sF
    have foot : A\T=R := (pieces A B b).1.symm.trans (h ▸ r)
    have trace : A∩T∈pointTraceFamily E T R := mem_image.mpr ⟨A,mem_filter.mpr ⟨a,foot⟩,rfl⟩
    exact mem_familyUnionProduct.mpr ⟨A∩T,trace,B,b,(pieces A B b).2.symm.trans (h ▸ eq)⟩
  · intro p
    obtain ⟨Q,q,B,b,h⟩ := mem_familyUnionProduct.mp p
    obtain ⟨A,a,eq⟩ := mem_image.mp q
    obtain ⟨ae,ar⟩ := mem_filter.mp a
    refine mem_image.mpr ⟨A∪B,mem_filter.mpr ⟨mem_familyUnionProduct.mpr ⟨A,ae,B,b,rfl⟩,
      (pieces A B b).1.trans ar⟩,?_⟩
    exact (pieces A B b).2.trans (eq ▸ h)

/-- An internal module with nonnegative aggregate weighted and
ordinary scores for all possible gate-trace inputs can be attached
to any exterior family without losing its weighted witness. -/
theorem cardinalityWeighted_local_module_transfer
    (E M : Finset (Finset V)) (T G K : Finset V) (kT : K⊆T) (kN : K.Nonempty)
    (internal : ∀ A∈M,A⊆T) (external : ∀ A∈E,A∩T⊆G)
    (loc : ∀ J : Finset (Finset V), (∀ P∈J,P⊆G) →
      (0≤∑ A∈disjointFamilyProduct J M,memberBlockScore K A) ∧
      (0≤∑ A∈disjointFamilyProduct J M,gateImbalance K A)) :
    ∃ x∈K,0≤score (disjointFamilyProduct E M) x := by
  classical
  let F := disjointFamilyProduct E M
  have h : 0≤∑ x∈K,score F x := by
    rw [gate_aggregate_split_by_traces F T K kT]
    apply sum_nonneg
    intro R _
    let J := pointTraceFamily E T R
    have hj : ∀ Q∈J,Q⊆G := by
      intro Q q
      obtain ⟨A,a,eq⟩ := mem_image.mp q
      exact eq ▸ external A (mem_filter.mp a).1
    obtain ⟨w,o⟩ := loc J hj
    change 0≤∑ P∈pointTraceFamily (disjointFamilyProduct E M) T R,framedGateScore K R.card P
    rw [product_trace_eq E M T R internal]
    unfold framedGateScore
    rw [sum_add_distrib,←mul_sum]
    exact add_nonneg w (Int.mul_nonneg (Int.natCast_nonneg _) o)
  by_contra! no
  exact (not_lt_of_ge h) (sum_neg (fun x xk => no x xk) kN)

theorem generated_local_module_transfer
    (E M : Finset (Finset V)) (T G K : Finset V) (kT : K⊆T) (kN : K.Nonempty)
    (internal : ∀ A∈M,A⊆T) (external : ∀ A∈E,A∩T⊆G)
    (loc : ∀ J : Finset (Finset V), (∀ P∈J,P⊆G) →
      (0≤∑ A∈disjointFamilyProduct J (generatedFamily M),memberBlockScore K A) ∧
      (0≤∑ A∈disjointFamilyProduct J (generatedFamily M),gateImbalance K A)) :
    ∃ x∈K,0≤score (generatedFamily (E∪M)) x := by
  rw [generatedFamily_union_of_generators]
  refine cardinalityWeighted_local_module_transfer (generatedFamily E) (generatedFamily M)
    T G K kT kN ?_ ?_ loc
  · intro A a
    obtain ⟨S,h,rfl⟩ := mem_generatedFamily.mp a
    intro x m
    obtain ⟨B,b,xb⟩ := mem_biUnion.mp m
    exact internal B (h b) xb
  · intro A a x m
    obtain ⟨S,h,rfl⟩ := mem_generatedFamily.mp a
    obtain ⟨v,xt⟩ := mem_inter.mp m
    obtain ⟨B,b,xb⟩ := mem_biUnion.mp v
    exact external B (h b) (mem_inter.mpr ⟨xb,xt⟩)

/-- An internal module only needs to handle union-closed local inputs
when the exterior family is itself union closed. -/
theorem cardinalityWeighted_closed_local_module_transfer
    (E M : Finset (Finset V)) (T G K : Finset V) (kT : K⊆T) (kN : K.Nonempty)
    (internal : ∀ A∈M,A⊆T) (external : ∀ A∈E,A∩T⊆G)
    (ec : ∀ A∈E,∀ B∈E,A∪B∈E)
    (loc : ∀ J : Finset (Finset V), (∀ P∈J,P⊆G) →
      (∀ P∈J,∀ Q∈J,P∪Q∈J) →
      (0≤∑ A∈disjointFamilyProduct J M,memberBlockScore K A) ∧
      (0≤∑ A∈disjointFamilyProduct J M,gateImbalance K A)) :
    ∃ x∈K,0≤score (disjointFamilyProduct E M) x := by
  classical
  let F := disjointFamilyProduct E M
  have h : 0≤∑ x∈K,score F x := by
    rw [gate_aggregate_split_by_traces F T K kT]
    apply sum_nonneg
    intro R _
    let J := pointTraceFamily E T R
    have hj : ∀ Q∈J,Q⊆G := by
      intro Q q
      obtain ⟨A,a,eq⟩ := mem_image.mp q
      exact eq ▸ external A (mem_filter.mp a).1
    obtain ⟨w,o⟩ := loc J hj (pointTraceFamily_closed E T R ec)
    change 0≤∑ P∈pointTraceFamily (disjointFamilyProduct E M) T R,framedGateScore K R.card P
    rw [product_trace_eq E M T R internal]
    unfold framedGateScore
    rw [sum_add_distrib,←mul_sum]
    exact add_nonneg w (Int.mul_nonneg (Int.natCast_nonneg _) o)
  by_contra! no
  exact (not_lt_of_ge h) (sum_neg (fun x xk => no x xk) kN)

theorem generated_closed_local_module_transfer
    (E M : Finset (Finset V)) (T G K : Finset V) (kT : K⊆T) (kN : K.Nonempty)
    (internal : ∀ A∈M,A⊆T) (external : ∀ A∈E,A∩T⊆G)
    (loc : ∀ J : Finset (Finset V), (∀ P∈J,P⊆G) →
      (∀ P∈J,∀ Q∈J,P∪Q∈J) →
      (0≤∑ A∈disjointFamilyProduct J (generatedFamily M),memberBlockScore K A) ∧
      (0≤∑ A∈disjointFamilyProduct J (generatedFamily M),gateImbalance K A)) :
    ∃ x∈K,0≤score (generatedFamily (E∪M)) x := by
  rw [generatedFamily_union_of_generators]
  refine cardinalityWeighted_closed_local_module_transfer (generatedFamily E) (generatedFamily M)
    T G K kT kN ?_ ?_ (generatedFamily_closed E) loc
  · intro A a
    obtain ⟨S,h,rfl⟩ := mem_generatedFamily.mp a
    intro x m
    obtain ⟨B,b,xb⟩ := mem_biUnion.mp m
    exact internal B (h b) xb
  · intro A a x m
    obtain ⟨S,h,rfl⟩ := mem_generatedFamily.mp a
    obtain ⟨v,xt⟩ := mem_inter.mp m
    obtain ⟨B,b,xb⟩ := mem_biUnion.mp v
    exact external B (h b) (mem_inter.mpr ⟨xb,xt⟩)

#print axioms cardinalityWeighted_local_module_transfer
#print axioms generated_local_module_transfer
#print axioms generated_closed_local_module_transfer
end UnionClosedBoundary
