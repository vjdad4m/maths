import CardinalityCompletionBudget
import Mathlib.Data.Finset.SDiff

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

def outsideFiber (F : Finset (Finset V)) (U R : Finset V) : Finset (Finset V) :=
  F.filter (fun A => A\U=R)

def pointTraceFamily (F : Finset (Finset V)) (U R : Finset V) : Finset (Finset V) :=
  (outsideFiber F U R).image fun A => A∩U

def ordinaryBalance (F : Finset (Finset V)) (x : V) : ℤ :=
  ∑ A∈F,if x∈A then 1 else -1

private theorem trace_union_sdiff (A B U : Finset V) :
    (A∪B)\U=(A\U)∪(B\U) := by
  ext v
  simp only [mem_sdiff,mem_union]
  tauto

private theorem trace_union_inter (A B U : Finset V) :
    (A∪B)∩U=(A∩U)∪(B∩U) := by
  ext v
  simp only [mem_inter,mem_union]
  tauto

theorem pointTraceFamily_closed
    (F : Finset (Finset V)) (U R : Finset V)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F) :
    ∀ P∈pointTraceFamily F U R,∀ Q∈pointTraceFamily F U R,P∪Q∈pointTraceFamily F U R := by
  intro P p Q q
  obtain ⟨A,a,rfl⟩ := mem_image.mp p
  obtain ⟨B,b,rfl⟩ := mem_image.mp q
  obtain ⟨af,ae⟩ := mem_filter.mp a
  obtain ⟨bf,be⟩ := mem_filter.mp b
  refine mem_image.mpr ⟨A∪B,mem_filter.mpr ⟨cl A af B bf,?_⟩,trace_union_inter A B U⟩
  rw [trace_union_sdiff,ae,be,union_self]

theorem anchor_mem_pointTraceFamily
    (F : Finset (Finset V)) (U R : Finset V) (uF : U∈F)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F)
    (r : R∈F.image (fun A => A\U)) :
    U∈pointTraceFamily F U R := by
  obtain ⟨A,a,eq⟩ := mem_image.mp r
  refine mem_image.mpr ⟨A∪U,mem_filter.mpr ⟨cl A a U uF,?_⟩,?_⟩
  · rw [trace_union_sdiff,eq,sdiff_self]; simp
  · exact inter_eq_right.mpr subset_union_right

theorem trace_inj_on_fiber
    (F : Finset (Finset V)) (U R : Finset V) :
    Set.InjOn (fun A : Finset V => A∩U) (↑(outsideFiber F U R) : Set (Finset V)) := by
  intro A a B b eq
  have ar := (mem_filter.mp a).2
  have br := (mem_filter.mp b).2
  change A∩U=B∩U at eq
  calc
    A = (A\U)∪(A∩U) := (sdiff_union_inter A U).symm
    _ = (B\U)∪(B∩U) := by rw [ar,br,eq]
    _ = B := sdiff_union_inter B U

theorem trace_add_internal_member
    (F : Finset (Finset V)) (T R P S : Finset V)
    (p : P∈pointTraceFamily F T R) (sf : S∈F) (st : S⊆T)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F) :
    P∪S∈pointTraceFamily F T R := by
  obtain ⟨A,a,ae⟩ := mem_image.mp p
  obtain ⟨aF,ar⟩ := mem_filter.mp a
  refine mem_image.mpr ⟨A∪S,mem_filter.mpr ⟨cl A aF S sf,?_⟩,?_⟩
  · rw [←ar]
    ext x
    simp only [mem_sdiff,mem_union]
    have h : x∈S→x∈T := fun xS => st xS
    tauto
  · rw [←ae]
    ext x
    simp only [mem_inter,mem_union]
    have h : x∈S→x∈T := fun xS => st xS
    tauto

/-- At a chosen point in the anchor, the exact fiber contribution is
its cardinality-weighted trace score plus the exterior size times its
ordinary membership balance on the traces. -/
theorem pointScore_outside_fiber_affine
    (F : Finset (Finset V)) (U R : Finset V) (x : V) (xU : x∈U) :
    (∑ A∈outsideFiber F U R,contribution x A)=score (pointTraceFamily F U R) x+
      (R.card:ℤ)*ordinaryBalance (pointTraceFamily F U R) x := by
  classical
  unfold score ordinaryBalance pointTraceFamily
  rw [sum_image (trace_inj_on_fiber F U R),sum_image (trace_inj_on_fiber F U R),mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro A a
  have same : A\U=R := (mem_filter.mp a).2
  have sized : A.card=R.card+(A∩U).card := by
    rw [←same,←card_union_of_disjoint (disjoint_sdiff_inter A U),sdiff_union_inter]
  have hx : x∈A∩U ↔ x∈A := by simp [xU]
  by_cases h : x∈A
  · simp [contribution,h,hx,sized,Nat.cast_add]
    omega
  · simp [contribution,h,hx,sized,Nat.cast_add]
    omega

/-- Exact arbitrary-anchor sum of the pointwise affine fiber scores. -/
theorem score_eq_trace_fiber_sum
    (F : Finset (Finset V)) (U : Finset V) (x : V) (xU : x∈U) :
    score F x =
      ∑ R∈F.image (fun A => A\U),
        (score (pointTraceFamily F U R) x + (R.card:ℤ)*ordinaryBalance (pointTraceFamily F U R) x) := by
  classical
  unfold score
  rw [←sum_fiberwise_of_maps_to
    (fun A (h : A∈F) => mem_image_of_mem (fun A => A\U) h) (contribution x)]
  apply sum_congr rfl
  intro R _
  exact pointScore_outside_fiber_affine F U R x xU

/-- A common point with double balance in all occupied fibers is
a global cardinality-weighted witness. The trace families may differ. -/
theorem score_nonnegative_from_pointTrace_fibers
    (F : Finset (Finset V)) (U : Finset V) (x : V) (xU : x∈U)
    (good : ∀ R∈F.image (fun A => A\U),
      0≤score (pointTraceFamily F U R) x ∧ 0≤ordinaryBalance (pointTraceFamily F U R) x) :
    0≤score F x := by
  rw [score_eq_trace_fiber_sum F U x xU]
  exact sum_nonneg (fun R r => add_nonneg (good R r).1
    (Int.mul_nonneg (Int.natCast_nonneg _) (good R r).2))

#print axioms pointTraceFamily_closed
#print axioms anchor_mem_pointTraceFamily
#print axioms score_eq_trace_fiber_sum
#print axioms score_nonnegative_from_pointTrace_fibers
end UnionClosedBoundary
