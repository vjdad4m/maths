import CardinalityGraphEdgeAugmentation

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Occurrence supports in the dual incidence system. When a
point occurs in exactly two generators it is an edge. -/
def generatorOccurrence (H : Finset (Finset V)) (x : V) : Finset (Finset V) :=
  H.filter (fun A => x∈A)

theorem generatedFamily_eq_occurrence_graph (H : Finset (Finset V)) :
    generatedFamily H=graphDerivedFamily (H.biUnion id) (generatorOccurrence H) H := by
  classical
  rw [graphDerivedFamily_eq_star_unions (H.biUnion id) (generatorOccurrence H) H
    (fun _ _ => filter_subset _ _)]
  congr 1
  have star (A : Finset V) (a : A∈H) :
      graphStar (H.biUnion id) (generatorOccurrence H) A=A := by
    ext x
    constructor
    · intro h
      exact (mem_filter.mp (mem_filter.mp h).2).2
    · intro h
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨A,a,h⟩,mem_filter.mpr ⟨a,h⟩⟩
  ext A
  constructor
  · intro a
    exact mem_image.mpr ⟨A,a,star A a⟩
  · intro img
    obtain ⟨B,b,ab⟩ := mem_image.mp img
    exact (star B b).symm.trans ab ▸ b

/-- Translating the dual graph criterion back to generators gives a
rank-unrestricted result for points of occurrence multiplicity
two when one occurrence edge is not the middle of an induced P4. -/
theorem cardinalityWeighted_generated_occurrence_graph
    (H : Finset (Finset V))
    (twice : ∀ y∈H.biUnion id,(generatorOccurrence H y).card=2)
    (x : V) (xh : x∈H.biUnion id) {A B : Finset V} (ne : A≠B)
    (ends : generatorOccurrence H x={A,B})
    (path : graphEdgeNoInducedPath (H.biUnion id) (generatorOccurrence H) A B) :
    0≤score (generatedFamily H) x := by
  rw [generatedFamily_eq_occurrence_graph]
  exact cardinalityWeighted_graph_edge_no_induced_path _ _ _
    (fun y yh => card_eq_two.mp (twice y yh)) x xh ne ends path

#print axioms generatedFamily_eq_occurrence_graph
#print axioms cardinalityWeighted_generated_occurrence_graph
end UnionClosedBoundary
