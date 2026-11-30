import CardinalityElevenNoCoatomAtlas
import CardinalityFiniteTwoUpper

namespace UnionClosedBoundary
open Finset
open NineMask (OmissionShape omissionShapeChoices_complete shapeSize_ge_length)
open FiniteMask
variable {V : Type*} [DecidableEq V]

/-- Eleven used points, in the absence of a ten-element member. -/
theorem cardinalityWeighted_eleven_no_coatom
    (F : Finset (Finset V)) (U : Finset V) (htop : U ∈ F) (u11 : U.card=11)
    (hsub : ∀ A ∈ F, A⊆U) (hu : ∀ A ∈ F, ∀ B ∈ F, A∪B∈F)
    (noCoatom : ∀ A ∈ F, A.card≠10) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1)) ≤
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
  obtain ⟨E⟩ := encode_finite_omission_shape 11 (by decide) F U htop u11 hsub hu
  have noSingleton (x : ℕ×ℕ) (hx : x∈E.shape) : x.1≠1 := by
    intro x1
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hx
    let a := full 11 ^^^ coreMask E.shape i
    have b : a∈shapeCoatoms 11 E.shape := by
      apply List.mem_map.mpr
      refine ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,?_⟩,rfl⟩
      rw [getElem!_pos E.shape i hi,e,x1]
      rfl
    obtain ⟨A,aF,_⟩ := mem_image.mp ((E.octic _).mp b)
    obtain ⟨f,n⟩ := mem_filter.mp aF
    exact noCoatom A f (by omega)
  have len : E.shape.length≤11 := (shapeSize_ge_length _ E.pos).trans_eq E.size
  have sh := omissionShapeChoices_complete E.shape 11 11 0 E.size len E.pos E.order (by simp)
  have h : E.shape∈elevenNoCoatomBoards := List.mem_filter.mpr
    ⟨sh,List.all_eq_true.mpr (fun p hp => by simpa using noSingleton p hp)⟩
  rcases elevenNoCoatomAtlas_covers _ h with cut|d|d
  · have cfg : twoUpperCheck 11 [(2,0),(2,7)] 12 2044 := by decide +kernel
    refine cardinalityWeighted_two_upper E htop u11 hsub hu 12 2044 (cut.symm ▸ cfg) ?_
    intro G gn gc lim
    exact cardinalityWeighted_nine G gn gc (lim.trans (by decide +kernel : 11-rank 11 12≤9))
  · obtain ⟨k,hk,shape⟩ := List.mem_map.mp d
    have g := List.mem_range.mp hk
    refine cardinalityWeighted_finite_single_core 11 (k+2) (9-k) (by omega) (by omega)
      F U htop u11 hsub hu E shape.symm ?_
    intro G gn gc lower
    exact cardinalityWeighted_nine G gn gc (lower.trans (by omega))
  · obtain ⟨W,_,r⟩ := List.mem_map.mp d
    have proof : LPProof 11 E.shape [2047] [] := r ▸ W.proof
    have known : ([2047] : List ℕ).toFinset ⊆ F.image E.f := by
      intro a ha
      exact E.known (List.mem_toFinset.mpr (List.mem_cons.mpr
        (Or.inl (List.mem_singleton.mp (List.mem_toFinset.mp ha)))))
    exact cardinalityWeighted_from_LPProof E hsub hu hmin _ known proof

#print axioms cardinalityWeighted_eleven_no_coatom
end UnionClosedBoundary
