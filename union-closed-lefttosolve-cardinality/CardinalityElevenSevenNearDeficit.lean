import CardinalityElevenSevenNearNormalized

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]

private def sevenNearSwaps : List (MaskRewire 11) := [
  [5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10],
  [0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10],
  [0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10],
  [0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10],
  [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]]

private theorem sevenNearSwap_valid :
    ∀ p∈sevenNearSwaps, shapeOrbitValid sevenLargeShape p ∧ rewireFn p (6 : Fin 11)=6 := by
  decide +kernel

private theorem sevenNearSwap_normalize : ∀ a : Fin 6,
    ∃ p∈sevenNearSwaps, rewireFn p (sevenLargeIndex a.val)=5 := by decide +kernel

private theorem sevenNear_mask_score_rewire (p : MaskRewire 11) (valid : rewireValid p)
    (i : Fin 11) (a : ℕ) (ha : a<2^11) :
    singletonMaskScore (rewireFn p i) (rewireMask p a)=singletonMaskScore i a := by
  unfold singletonMaskScore
  rw [rewire_rank p valid a ha,rewire_mask_bit p valid a i]

/-- In the seven-ten-set large shape, any optional upper score at most
−200 forces one of four exactly certified patterns. -/
theorem cardinalityWeighted_eleven_seven_near_deficit
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape=sevenLargeShape)
    (a : Fin 6)
    (na : (∑ m∈sevenLargeMasks F E.f,singletonMaskScore (sevenLargeIndex a.val) m)≤ -200) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  classical
  obtain ⟨p,pL,pa⟩ := sevenNearSwap_normalize a
  obtain ⟨pv,keep⟩ := sevenNearSwap_valid p pL
  have vp : shapeOrbitValid E.shape p := sh.symm ▸ pv
  let D := orbitEncoding E p vp
  have ds : D.shape=sevenLargeShape := (orbitEncoding_shape E p vp).trans sh
  let M := (F.image E.f).filter (fun q => q.testBit 6=true)
  let N := (F.image D.f).filter (fun q => q.testBit 6=true)
  have same (A : Finset V) : (D.f A).testBit 6=(E.f A).testBit 6 := by
    have h := rewire_mask_bit p vp.1.1 (E.f A) (6 : Fin 11)
    rw [keep] at h
    exact h
  have eq : N=M.image (rewireMask p) := by
    ext m
    constructor
    · intro mn
      obtain ⟨aN,bit⟩ := mem_filter.mp mn
      obtain ⟨A,aF,hm⟩ := mem_image.mp aN
      have v : (E.f A).testBit 6=true := (same A).symm ▸ (hm.symm ▸ bit)
      exact mem_image.mpr ⟨E.f A,mem_filter.mpr ⟨mem_image_of_mem _ aF,v⟩,
        (orbitEncoding_f E p vp A).symm.trans hm⟩
    · intro mn
      obtain ⟨t,tM,hm⟩ := mem_image.mp mn
      obtain ⟨tI,t5⟩ := mem_filter.mp tM
      obtain ⟨A,aF,ht⟩ := mem_image.mp tI
      have raw : D.f A=m := (orbitEncoding_f E p vp A).trans
        ((congrArg (rewireMask p) ht).trans hm)
      have v : (D.f A).testBit 6=true := (same A).trans (ht.symm ▸ t5)
      exact mem_filter.mpr ⟨mem_image.mpr ⟨A,aF,raw⟩,raw ▸ v⟩
  have lim (m : ℕ) (hm : m∈M) : m<2^11 := by
    obtain ⟨A,aF,rfl⟩ := mem_image.mp (mem_filter.mp hm).1
    exact E.bound A
  have scoreEq (i : Fin 11) :
      (∑ m∈N,singletonMaskScore (rewireFn p i) m)=∑ m∈M,singletonMaskScore i m := by
    rw [eq,sum_image (fun m hm n hn h => rewire_inj p vp.1.1 (lim _ hm) (lim _ hn) h)]
    exact sum_congr rfl (fun m hm => sevenNear_mask_score_rewire p vp.1.1 i m (lim m hm))
  refine cardinalityWeighted_eleven_seven_near_deficit_normalized D hsub hu hmin ds ?_
  change (∑ m∈N,singletonMaskScore (5 : Fin 11) m)≤ -200
  rw [←pa,scoreEq]
  exact na


#print axioms cardinalityWeighted_eleven_seven_near_deficit
end UnionClosedBoundary.FiniteMask
