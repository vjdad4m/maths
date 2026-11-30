import CardinalityDisjointProductCriterion
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- All finite unions of members of a generating family, including
the empty union. -/
def generatedFamily (H : Finset (Finset V)) : Finset (Finset V) :=
  H.powerset.image (fun S => S.biUnion id)

theorem mem_generatedFamily {H : Finset (Finset V)} {A : Finset V} :
    A∈generatedFamily H ↔ ∃ S : Finset (Finset V), S⊆H ∧ S.biUnion id=A := by
  simp only [generatedFamily,mem_image,mem_powerset]

theorem empty_mem_generatedFamily (H : Finset (Finset V)) : ∅∈generatedFamily H :=
  mem_generatedFamily.mpr ⟨∅,empty_subset _,by simp⟩

theorem generatedFamily_contains {H : Finset (Finset V)} {A : Finset V} (h : A∈H) :
    A∈generatedFamily H := mem_generatedFamily.mpr ⟨{A},singleton_subset_iff.mpr h,by simp⟩

theorem generatedFamily_closed (H : Finset (Finset V)) :
    ∀ A∈generatedFamily H,∀ B∈generatedFamily H,A∪B∈generatedFamily H := by
  intro A a B b
  obtain ⟨S,sH,rfl⟩ := mem_generatedFamily.mp a
  obtain ⟨T,tH,rfl⟩ := mem_generatedFamily.mp b
  refine mem_generatedFamily.mpr ⟨S∪T,union_subset sH tH,?_⟩
  ext x
  simp only [mem_biUnion,mem_union,id_eq]
  constructor
  · rintro ⟨D,h|h,m⟩
    · exact Or.inl ⟨D,h,m⟩
    · exact Or.inr ⟨D,h,m⟩
  · rintro (⟨D,h,m⟩|⟨D,h,m⟩)
    · exact ⟨D,Or.inl h,m⟩
    · exact ⟨D,Or.inr h,m⟩

theorem generatedFamily_support {H : Finset (Finset V)} {A : Finset V}
    (a : A∈generatedFamily H) : A⊆H.biUnion id := by
  obtain ⟨S,sH,rfl⟩ := mem_generatedFamily.mp a
  intro x h
  obtain ⟨B,b,m⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨B,sH b,m⟩

theorem generatedFamily_restrict (H : Finset (Finset V)) (U : Finset V) :
    (generatedFamily H).filter (fun A => A⊆U) =
      generatedFamily (H.filter (fun A => A⊆U)) := by
  ext A
  constructor
  · intro h
    obtain ⟨a,aU⟩ := mem_filter.mp h
    obtain ⟨S,sH,rfl⟩ := mem_generatedFamily.mp a
    refine mem_generatedFamily.mpr ⟨S,?_,rfl⟩
    intro B b
    exact mem_filter.mpr ⟨sH b,fun x m => aU (mem_biUnion.mpr ⟨B,b,m⟩)⟩
  · intro h
    obtain ⟨S,sH,rfl⟩ := mem_generatedFamily.mp h
    refine mem_filter.mpr ⟨mem_generatedFamily.mpr ⟨S,fun B b => (mem_filter.mp (sH b)).1,rfl⟩,?_⟩
    intro x m
    obtain ⟨B,b,xB⟩ := mem_biUnion.mp m
    exact (mem_filter.mp (sH b)).2 xB

theorem generatedFamily_projection (H : Finset (Finset V)) (U : Finset V)
    (sep : ∀ A∈H, A⊆U ∨ Disjoint A U)
    (A : Finset V) (a : A∈generatedFamily H) : A∩U∈generatedFamily H := by
  obtain ⟨S,sH,rfl⟩ := mem_generatedFamily.mp a
  refine mem_generatedFamily.mpr ⟨S.filter (fun B => B⊆U),(filter_subset _ _).trans sH,?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨B,b,xB⟩ := mem_biUnion.mp h
    obtain ⟨bS,bU⟩ := mem_filter.mp b
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨B,bS,xB⟩,bU xB⟩
  · intro h
    obtain ⟨bigs,xU⟩ := mem_inter.mp h
    obtain ⟨B,bS,xB⟩ := mem_biUnion.mp bigs
    refine mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨bS,?_⟩,xB⟩
    exact (sep B (sH bS)).resolve_right (fun d => Finset.disjoint_left.mp d xB xU)

/-- Separating the generators between two complementary supports
really does factor the generated family as a full product. -/
theorem generatedFamily_disjoint_factors (H : Finset (Finset V)) (U W : Finset V)
    (uw : Disjoint U W)
    (sep : ∀ A∈H, A⊆U ∨ A⊆W) :
    generatedFamily H=disjointFamilyProduct
      (generatedFamily (H.filter (fun A => A⊆U))) (generatedFamily (H.filter (fun A => A⊆W))) := by
  have hu (A : Finset V) (h : A∈H) : A⊆U ∨ Disjoint A U :=
    (sep A h).imp_right (fun a => uw.symm.mono_left a)
  have hw (A : Finset V) (h : A∈H) : A⊆W ∨ Disjoint A W :=
    (sep A h).symm.imp_right (fun a => uw.mono_left a)
  have inside (A : Finset V) (a : A∈generatedFamily H) : A⊆U∪W := by
    intro x xA
    obtain ⟨B,b,xB⟩ := mem_biUnion.mp (generatedFamily_support a xA)
    exact (sep B b).elim (fun le => mem_union_left _ (le xB)) (fun le => mem_union_right _ (le xB))
  rw [←generatedFamily_restrict H U,←generatedFamily_restrict H W]
  exact disjoint_product_of_projections _ _ _ inside (generatedFamily_closed H)
    (generatedFamily_projection H U hu) (generatedFamily_projection H W hw)

#print axioms generatedFamily_disjoint_factors
end UnionClosedBoundary
