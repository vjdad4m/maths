import CardinalityExteriorPromotion
import CardinalityLatticeTraceFibers
import Mathlib.Data.Finset.Max

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem nonempty_subfamily_union
    (H K : Finset (Finset V)) (kn : K.Nonempty) (sub : K⊆H)
    (cl : ∀ A∈H,∀ B∈H,A∪B∈H) :
    K.biUnion id∈H := by
  classical
  induction K using Finset.induction_on with
  | empty => simp at kn
  | insert A K ak ih =>
    rw [biUnion_insert]
    have aH : A∈H := sub (mem_insert_self _ _)
    by_cases he : K=∅
    · subst K
      simpa using aH
    · have ks : K⊆H := fun _ h => sub (mem_insert_of_mem h)
      exact cl A aH (K.biUnion id) (ih (nonempty_iff_ne_empty.mpr he) ks)

private theorem projected_exterior_closed
    (F : Finset (Finset V)) (T : Finset V)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F) :
    ∀ R∈F.image (fun A => A\T),∀ S∈F.image (fun A => A\T),
      R∪S∈F.image (fun A => A\T) := by
  intro R r S s
  obtain ⟨A,a,rfl⟩ := mem_image.mp r
  obtain ⟨B,b,rfl⟩ := mem_image.mp s
  apply mem_image.mpr
  refine ⟨A∪B,cl A a B b,?_⟩
  ext x
  simp only [mem_union,mem_sdiff]
  tauto

/-- Arbitrarily complicated anchor fibers can be carried along by
an intersection-closed exterior projection whenever its members are
themselves present as pure exteriors in the original family. -/
theorem cardinalityWeighted_lattice_pure_projection
    (F : Finset (Finset V)) (T : Finset V)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F)
    (someExterior : ∃ A∈F, (A\T).Nonempty)
    (pure : ∀ A∈F,A\T∈F)
    (interCl : ∀ R∈F.image (fun A => A\T),∀ S∈F.image (fun A => A\T),
      R∩S∈F.image (fun A => A\T)) :
    ∃ y, y∉T ∧ 0≤score F y := by
  classical
  let H := F.image (fun A => A\T)
  let U := H.biUnion id
  obtain ⟨A,aF,z,zR⟩ := someExterior
  have ar : A\T∈H := mem_image_of_mem _ aF
  have hN : H.Nonempty := ⟨A\T,ar⟩
  have Uin : U∈H := nonempty_subfamily_union H H hN Subset.rfl (projected_exterior_closed F T cl)
  have un : U.Nonempty := ⟨z,mem_biUnion.mpr ⟨A\T,ar,zR⟩⟩
  obtain ⟨y,yU,dominant⟩ := exists_max_image U (fun x => (H.filter (fun S => x∈S)).card) un
  obtain ⟨D,dH,dy,stable⟩ := lattice_trace_stable_block_of_dominance H U y yU Uin interCl
    (fun x xu _ _ => dominant x xu)
  obtain ⟨B,bF,bd⟩ := mem_image.mp dH
  have pureD : D∈F := bd ▸ pure B bF
  have dt : Disjoint D T := by
    rw [←bd]
    exact disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  refine ⟨y,disjoint_left.mp dt dy,
    score_nonnegative_of_pure_exterior_promotion F T D y dy pureD dt cl ?_⟩
  intro R r S s yr ys eq
  ext z
  by_cases zd : z∈D
  · exact stable R r S s yr ys z zd
  · have h : z∈R∪D ↔ z∈S∪D := by rw [eq]
    simpa [zd] using h

#print axioms cardinalityWeighted_lattice_pure_projection
end UnionClosedBoundary
