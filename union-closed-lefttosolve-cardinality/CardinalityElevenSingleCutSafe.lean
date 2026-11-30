import CardinalityFiniteOmissionLPSemantics
import CardinalityFiniteSingleCore

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]

/-- Cutting any one point reduces the eleven-point inequality to the ten-point
theorem if the upper slice contributes nonnegatively to every uncut point. -/
theorem cardinalityWeighted_eleven_single_cut_safe_given_ten
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (j : Fin 11)
    (safe : ∀ i : Fin 11, i≠j → 0≤∑ a∈(F.image E.f).filter (fun a => a.testBit j.val=true),
      singletonMaskScore i a)
    (small : ∀ J : Finset (Finset V), (∃ A∈J,A.Nonempty) →
      (∀ A∈J,∀ B∈J,A∪B∈J) → (J.biUnion id).card≤10 →
      ∃ x : V, (∑ A∈J.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈J.filter (fun A => x∈A), A.card) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  classical
  obtain ⟨z,zU,eqz⟩ := point_of_slot F U E j
  let G := F.filter (fun A => ¬Disjoint ({z} : Finset V) A)
  have bit (A : Finset V) (aF : A∈F) :
      (¬Disjoint ({z} : Finset V) A) ↔ (E.f A).testBit j.val=true := by
    have h := mem_point_iff_bit E z zU j eqz A (hsub _ aF)
    change (z∈A ↔ (E.f A).testBit j.val=true) at h
    simpa only [disjoint_singleton_left,not_not] using h
  have im : G.image E.f = (F.image E.f).filter (fun a => a.testBit j.val=true) := by
    ext q
    constructor
    · intro qg
      obtain ⟨A,aG,rfl⟩ := mem_image.mp qg
      obtain ⟨aF,aZ⟩ := mem_filter.mp aG
      exact mem_filter.mpr ⟨mem_image_of_mem _ aF,(bit A aF).mp aZ⟩
    · intro qF
      obtain ⟨img,z⟩ := mem_filter.mp qF
      obtain ⟨A,aF,rfl⟩ := mem_image.mp img
      exact mem_image_of_mem _ (mem_filter.mpr ⟨aF,(bit A aF).mpr z⟩)
  refine cardinalityWeighted_cut_lift F U {z} htop hsub hu
    (singleton_subset_iff.mpr zU) (singleton_nonempty z) ?_ ?_ ?_
  · intro J n cl sz
    exact small J n cl (by rwa [card_sdiff_of_subset (singleton_subset_iff.mpr zU),hU,card_singleton] at sz)
  · intro A _ za
    exact singleton_subset_iff.mpr (by simpa only [disjoint_singleton_left,not_not] using za)
  · intro y yCut
    have yU := (mem_sdiff.mp yCut).1
    refine ⟨y,yU,fun _ _ t => t,?_⟩
    change 0≤score G y
    obtain ⟨i,iy⟩ := finite_mask_slot_of_point E y yU
    have ne : i≠j := by
      intro h
      have raw : E.f ({y} : Finset V)=E.f {z} := by rw [iy,h,eqz]
      have e := E.inj _ (singleton_subset_iff.mpr yU) _ (singleton_subset_iff.mpr zU) raw
      have same : y=z := by simpa only [singleton_inj] using e
      exact (mem_sdiff.mp yCut).2 (by simp [same])
    have bound := safe i ne
    rw [←im,sum_image (fun A aG B bG eq =>
      E.inj _ (hsub _ (mem_filter.mp aG).1) _ (hsub _ (mem_filter.mp bG).1) eq)] at bound
    have cmp : (∑ A∈G, singletonMaskScore i (E.f A))=score G y := by
      unfold score
      apply sum_congr rfl
      intro A aG
      have aF := (mem_filter.mp aG).1
      have e := mem_point_iff_bit E y yU i iy A (hsub _ aF)
      by_cases ya : y∈A
      · simp [singletonMaskScore,rank,contribution,ya,e.mp ya,E.rank _ (hsub _ aF)]
      · have zb : (E.f A).testBit i.val=false :=
          Bool.eq_false_iff.mpr (fun hit => ya (e.mpr hit))
        simp [singletonMaskScore,rank,contribution,ya,zb,E.rank _ (hsub _ aF)]
        omega
    exact cmp ▸ bound

#print axioms cardinalityWeighted_eleven_single_cut_safe_given_ten

end UnionClosedBoundary.FiniteMask
