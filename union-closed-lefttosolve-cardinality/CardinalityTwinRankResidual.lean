import CardinalityCanonicalTwins
import CardinalityRankThreeResidual

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

theorem generatorSignature_restrict
    (F H : Finset (Finset V)) (sub : H⊆F) (x : V) :
    generatorSignature H x=generatorSignature F x∩H := by
  ext A
  simp only [generatorSignature,mem_filter,mem_inter]
  exact ⟨fun ⟨h,m⟩ => ⟨⟨sub h,m⟩,h⟩,fun ⟨⟨_,m⟩,h⟩ => ⟨h,m⟩⟩

theorem generator_signature_count_mono
    (F H : Finset (Finset V)) (sub : H⊆F) (A : Finset V) :
    (A.image (generatorSignature H)).card≤(A.image (generatorSignature F)).card := by
  classical
  have map : A.image (generatorSignature H)=
      (A.image (generatorSignature F)).image (·∩H) := by
    rw [image_image]
    apply congrArg (fun f : V→Finset (Finset V) => A.image f)
    funext x
    exact generatorSignature_restrict F H sub x
  rw [map]
  exact card_image_le

/-- A weighted counterexample needs an essential member using
at least four different occurrence signatures. Even after allowing
members of every physical size, three-signature members cannot
generate it. -/
theorem weighted_counterexample_has_large_essential_twin_rank
    (F : Finset (Finset V)) (used : (F.biUnion id).Nonempty)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F)
    (none : ∀ x∈F.biUnion id,score F x<0) :
    let H := F.filter (fun A => (A.image (generatorSignature F)).card≤3)
    ∃ A∈F,4≤(A.image (generatorSignature F)).card ∧ A∉generatedFamily H := by
  classical
  intro H
  by_contra! h
  have hF : H⊆F := filter_subset _ _
  have inGen (A : Finset V) (a : A∈F) : A∈generatedFamily H := by
    by_cases small : (A.image (generatorSignature F)).card≤3
    · exact generatedFamily_contains (mem_filter.mpr ⟨a,small⟩)
    · exact h A a (by omega)
  have eq : generatedFamily H=insert ∅ F := by
    apply Subset.antisymm (generatedFamily_subset_adjoined_empty F H hF cl)
    intro A a
    rcases mem_insert.mp a with rfl|a
    · exact empty_mem_generatedFamily H
    · exact inGen A a
  have hUsed : (H.biUnion id).Nonempty := by
    obtain ⟨x,xf⟩ := used
    obtain ⟨A,a,xa⟩ := mem_biUnion.mp xf
    exact ⟨x,generatedFamily_support (inGen A a) xa⟩
  have hsmall (A : Finset V) (a : A∈H) : (A.image (generatorSignature H)).card≤3 :=
    (generator_signature_count_mono F H hF A).trans ((mem_filter.mp a).2)
  obtain ⟨x,xh,win⟩ := cardinalityWeighted_generated_three_twin_classes H hUsed hsmall
  obtain ⟨A,a,xa⟩ := mem_biUnion.mp xh
  have xF := mem_biUnion.mpr ⟨A,hF a,xa⟩
  rw [eq] at win
  exact (not_lt_of_ge (score_nonnegative_from_adjoined_empty F x win)) (none x xF)

#print axioms weighted_counterexample_has_large_essential_twin_rank
end UnionClosedBoundary
