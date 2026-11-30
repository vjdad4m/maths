import CardinalityTenTwoCoatomAtlas
import CardinalityTenOneCoatom

namespace UnionClosedBoundary
open Finset
open FiniteMask
open NineMask (omissionShapeChoices_complete shapeSize_ge_length)
variable {V : Type*} [DecidableEq V]

/-- The ten-point cardinality-weighted inequality with exactly two coatoms. -/
theorem cardinalityWeighted_ten_exactly_two_coatoms
    (F : Finset (Finset V)) (U : Finset V) (htop : U∈F) (u10 : U.card=10)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (two : (F.filter (fun A => A.card=9)).card=2) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  classical
  by_cases hsmall : ∃ A ∈ F, A.Nonempty ∧ A.card ≤ 2
  · obtain ⟨A,hA,hAN,h2⟩ := hsmall
    have pos := card_pos.mpr hAN
    rcases (show A.card = 1 ∨ A.card = 2 by omega) with e|e
    · obtain ⟨a,rfl⟩ := card_eq_one.mp e
      apply cardinalityWeighted_toggle F {a} a hA (by simp) hu
      intro B hB
      simpa using (mem_filter.mp hB).2
    · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp e
      exact cardinalityWeighted_of_pair F ab hA hu
  have hmin (A : Finset V) (ha : A ∈ F) (hn : A.Nonempty) : 3 ≤ A.card := by
    by_contra! h
    exact hsmall ⟨A,ha,hn,by omega⟩
  obtain ⟨E⟩ := encode_finite_omission_shape 10 (by decide) F U htop u10 hsub hu
  have eq : (shapeCoatoms 10 E.shape).toFinset = (F.filter (fun A => A.card=9)).image E.f := by
    have fil : F.filter (fun A => A.card+1=10) = F.filter (fun A => A.card=9) := by
      ext A
      simp only [mem_filter, show ∀ k : Nat, k + 1 = 10 ↔ k = 9 from by intro k; omega]
    ext a
    rw [List.mem_toFinset,E.octic,fil]
  have cnt : (shapeCoatoms 10 E.shape).toFinset.card=2 := by
    rw [eq,card_image_of_injOn (fun _ a _ b e =>
      E.inj _ (hsub _ (mem_filter.mp a).1) _ (hsub _ (mem_filter.mp b).1) e)]
    exact two
  have len : E.shape.length≤10 := (shapeSize_ge_length _ E.pos).trans_eq E.size
  have mem : E.shape∈tenTwoCoatomBoards := List.mem_filter.mpr
    ⟨omissionShapeChoices_complete E.shape 10 10 0 E.size len E.pos E.order (by simp),decide_eq_true cnt⟩
  rcases tenTwoCoatomAtlas_covers _ mem with c|c
  · have lower : 10-rank 10 2≤9 := by decide +kernel
    have cfg : twoUpperCheck 10 [(1,0),(1,8)] 2 1022 := by decide +kernel
    refine cardinalityWeighted_two_upper E htop u10 hsub hu 2 1022 (c.symm ▸ cfg) ?_
    intro G gn gc card
    exact cardinalityWeighted_nine G gn gc (card.trans lower)
  · obtain ⟨R,_,eq⟩ := List.mem_map.mp c
    have done : ShapeUnsat 10 E.shape [] := eq ▸ R.proof
    exact cardinalityWeighted_shape_proof F U E hsub hu hmin done

/-- The ten-point case with at most two nine-element members. -/
theorem cardinalityWeighted_ten_at_most_two_coatoms
    (F : Finset (Finset V)) (U : Finset V) (htop : U∈F) (u10 : U.card=10)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (few : (F.filter (fun A => A.card=9)).card≤2) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  by_cases low : (F.filter (fun A => A.card=9)).card≤1
  · exact cardinalityWeighted_ten_at_most_one_coatom F U htop u10 hsub hu low
  exact cardinalityWeighted_ten_exactly_two_coatoms F U htop u10 hsub hu (by omega)

#print axioms cardinalityWeighted_ten_at_most_two_coatoms
end UnionClosedBoundary
