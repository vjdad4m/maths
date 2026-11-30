import CardinalityGeneratedFamilies
import CardinalityStrictMajorityLayer

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- If the generators are separated by two supports and one nonempty
factor's nonempty generators are strict majorities of its support,
its union closure satisfies the cardinality-weighted inequality. The
other factor has no size or rank restrictions. -/
theorem generated_family_majority_factor_has_witness
    (H : Finset (Finset V)) (U W : Finset V) (k : ℕ)
    (uw : Disjoint U W) (r : U.card+1≤2*k)
    (sep : ∀ A∈H,A⊆U ∨ A⊆W)
    (min : ∀ A∈H,A⊆U → A.Nonempty → k≤A.card)
    (someMember : ∃ A∈H,A⊆U ∧ A.Nonempty) :
    ∃ x∈U, 0≤score (generatedFamily H) x := by
  classical
  let G := H.filter (fun A => A⊆U)
  let J := H.filter (fun A => A⊆W)
  have gU (A : Finset V) (a : A∈generatedFamily G) : A⊆U := by
    intro x xA
    obtain ⟨C,c,xC⟩ := mem_biUnion.mp (generatedFamily_support a xA)
    exact (mem_filter.mp c).2 xC
  have jW (A : Finset V) (a : A∈generatedFamily J) : A⊆W := by
    intro x xA
    obtain ⟨C,c,xC⟩ := mem_biUnion.mp (generatedFamily_support a xA)
    exact (mem_filter.mp c).2 xC
  have sizes (A : Finset V) (big : A∈generatedFamily G) (hn : A.Nonempty) :
      k≤A.card := by
    obtain ⟨S,sG,rfl⟩ := mem_generatedFamily.mp big
    obtain ⟨x,hx⟩ := hn
    obtain ⟨B,bS,xB⟩ := mem_biUnion.mp hx
    obtain ⟨bH,bU⟩ := mem_filter.mp (sG bS)
    exact (min B bH bU ⟨x,xB⟩).trans
      (card_le_card (fun y yB => mem_biUnion.mpr ⟨B,bS,yB⟩))
  obtain ⟨C,cH,cU,cN⟩ := someMember
  have cG : C∈G := mem_filter.mpr ⟨cH,cU⟩
  obtain ⟨x,xU,h,ord⟩ := strict_majority_family_has_double_witness
      (generatedFamily G) U k r gU sizes ⟨C,generatedFamily_contains cG,cN⟩
  refine ⟨x,xU,?_⟩
  rw [generatedFamily_disjoint_factors H U W uw sep]
  exact score_nonnegative_disjoint_family_product _ _ U W uw gU jW x xU h ord

#print axioms generated_family_majority_factor_has_witness
end UnionClosedBoundary
