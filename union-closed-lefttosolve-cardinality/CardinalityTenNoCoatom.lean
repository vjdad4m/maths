import CardinalityTenNoCoatomAtlas

namespace UnionClosedBoundary
open Finset
open NineMask (OmissionShape omissionShapeChoices_complete shapeSize_ge_length shapeCode)
open FiniteMask

variable {V : Type*} [DecidableEq V]

/-- The cardinality-weighted union-closed inequality for every ten-point
family with no nine-element member. -/
theorem cardinalityWeighted_ten_no_coatom
    (F : Finset (Finset V)) (U : Finset V) (htop : U ∈ F) (u10 : U.card=10)
    (hsub : ∀ A ∈ F, A⊆U) (hu : ∀ A ∈ F, ∀ B ∈ F, A∪B∈F)
    (noCoatom : ∀ A ∈ F, A.card≠9) :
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
  obtain ⟨E⟩ := encode_finite_omission_shape 10 (by decide) F U htop u10 hsub hu
  have shapeMin (x : ℕ×ℕ) (hx : x∈E.shape) : 20 ≤ shapeCode x := by
    have p := E.pos x hx
    have xne : x.1≠1 := by
      intro x1
      obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hx
      let a := full 10 ^^^ coreMask E.shape i
      have b : a∈shapeCoatoms 10 E.shape := by
        apply List.mem_map.mpr
        refine ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,?_⟩,rfl⟩
        rw [getElem!_pos E.shape i hi,e,x1]
        rfl
      obtain ⟨A,aF,_⟩ := mem_image.mp ((E.octic _).mp b)
      obtain ⟨f,n⟩ := mem_filter.mp aF
      exact noCoatom A f (by omega)
    unfold shapeCode
    omega
  have len : E.shape.length≤10 := (shapeSize_ge_length _ E.pos).trans_eq E.size
  have sh := omissionShapeChoices_complete E.shape 10 10 20 E.size len E.pos E.order shapeMin
  rcases tenNoCoatomAtlas_covers _ sh with d|d
  · exact cardinalityWeighted_ten_single_core F U htop u10 hsub hu E d
  · obtain ⟨W,_,r⟩ := List.mem_map.mp d
    have h : LPProof 10 E.shape [1023] [] := r ▸ W.proof
    have known : ([1023] : List ℕ).toFinset ⊆ F.image E.f := by
      intro a ha
      exact E.known (List.mem_toFinset.mpr (List.mem_cons.mpr
        (Or.inl (List.mem_singleton.mp (List.mem_toFinset.mp ha)))))
    exact cardinalityWeighted_from_LPProof E hsub hu hmin _ known h

#print axioms cardinalityWeighted_ten_no_coatom
end UnionClosedBoundary
