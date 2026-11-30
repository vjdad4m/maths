import CardinalityElevenNoCoatom
import CardinalityElevenOneAtlas
import CardinalityTenCompleteStrong

namespace UnionClosedBoundary
open Finset FiniteMask
open NineMask (omissionShapeChoices_complete shapeSize_ge_length)
variable {V : Type*} [DecidableEq V]

/-- Eleven points with exactly one ten-element member. -/
theorem cardinalityWeighted_eleven_exactly_one_coatom
    (F : Finset (Finset V)) (U : Finset V) (htop : U∈F) (u11 : U.card=11)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (one : (F.filter (fun A => A.card=10)).card=1) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  classical
  by_cases hsmall : ∃ A ∈ F, A.Nonempty ∧ A.card ≤ 2
  · obtain ⟨A,hA,hAN,h2⟩ := hsmall
    have pos := card_pos.mpr hAN
    rcases (show A.card=1 ∨ A.card=2 by omega) with e|e
    · obtain ⟨a,rfl⟩ := card_eq_one.mp e
      apply cardinalityWeighted_toggle F {a} a hA (by simp) hu
      intro B hB
      simpa using (mem_filter.mp hB).2
    · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp e
      exact cardinalityWeighted_of_pair F ab hA hu
  have hmin (A : Finset V) (ha : A∈F) (hn : A.Nonempty) : 3≤A.card := by
    by_contra! h
    exact hsmall ⟨A,ha,hn,by omega⟩
  obtain ⟨E⟩ := encode_finite_omission_shape 11 (by decide) F U htop u11 hsub hu
  have eq : (shapeCoatoms 11 E.shape).toFinset = (F.filter (fun A => A.card=10)).image E.f := by
    have fil : F.filter (fun A => A.card+1=11) = F.filter (fun A => A.card=10) := by
      ext A
      simp only [mem_filter, show ∀ k : Nat, k + 1 = 11 ↔ k = 10 from by intro k; omega]
    ext a
    rw [List.mem_toFinset,E.octic,fil]
  have cnt : (shapeCoatoms 11 E.shape).toFinset.card=1 := by
    rw [eq,card_image_of_injOn (fun _ a _ b e =>
      E.inj _ (hsub _ (mem_filter.mp a).1) _ (hsub _ (mem_filter.mp b).1) e)]
    exact one
  have len : E.shape.length≤11 := (shapeSize_ge_length _ E.pos).trans_eq E.size
  have mem : E.shape∈elevenOneChoices := List.mem_filter.mpr
    ⟨omissionShapeChoices_complete E.shape 11 11 0 E.size len E.pos E.order (by simp),decide_eq_true cnt⟩
  rcases elevenOne_cover _ mem with s|cut|tab
  · exact cardinalityWeighted_finite_single_core 11 1 10 (by decide) (by decide)
      F U htop u11 hsub hu E s cardinalityWeighted_ten
  · obtain ⟨W,_,e⟩ := List.mem_map.mp cut
    refine cardinalityWeighted_two_upper E htop u11 hsub hu W.c W.r (e ▸ W.valid) ?_
    intro G gn gc gsize
    exact cardinalityWeighted_ten G gn gc (gsize.trans W.width)
  · obtain ⟨W,_,e⟩ := List.mem_map.mp tab
    have cert : ShapeUnsat 11 E.shape [] := e ▸ W.2
    exact cardinalityWeighted_shape_proof F U E hsub hu hmin cert

/-- Eleven points with at most one ten-element member. -/
theorem cardinalityWeighted_eleven_at_most_one_coatom
    (F : Finset (Finset V)) (U : Finset V) (htop : U∈F) (u11 : U.card=11)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (few : (F.filter (fun A => A.card=10)).card≤1) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  by_cases e : (F.filter (fun A => A.card=10)).card=1
  · exact cardinalityWeighted_eleven_exactly_one_coatom F U htop u11 hsub hu e
  have zero : (F.filter (fun A => A.card=10)).card=0 := by omega
  refine cardinalityWeighted_eleven_no_coatom F U htop u11 hsub hu ?_
  intro A aF a10
  have m : A∈F.filter (fun A => A.card=10) := mem_filter.mpr ⟨aF,a10⟩
  rw [card_eq_zero.mp zero] at m
  exact notMem_empty _ m

#print axioms cardinalityWeighted_eleven_at_most_one_coatom
end UnionClosedBoundary
