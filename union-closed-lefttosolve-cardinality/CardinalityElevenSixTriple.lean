import CardinalityElevenSixTripleNormalized

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]
set_option maxRecDepth 39000
set_option maxHeartbeats 23000000
set_option synthInstance.maxSize 256

private def sixTriplePermutations : List (MaskRewire 11) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],
  [0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10],
  [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10],
  [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10],
  [0, 1, 4, 2, 3, 5, 6, 7, 8, 9, 10],
  [0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10],
  [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10],
  [0, 2, 1, 4, 3, 5, 6, 7, 8, 9, 10],
  [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10],
  [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10],
  [0, 2, 4, 1, 3, 5, 6, 7, 8, 9, 10],
  [0, 2, 4, 3, 1, 5, 6, 7, 8, 9, 10],
  [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10],
  [0, 3, 1, 4, 2, 5, 6, 7, 8, 9, 10],
  [0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10],
  [0, 3, 2, 4, 1, 5, 6, 7, 8, 9, 10],
  [0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10],
  [0, 3, 4, 2, 1, 5, 6, 7, 8, 9, 10],
  [0, 4, 1, 2, 3, 5, 6, 7, 8, 9, 10],
  [0, 4, 1, 3, 2, 5, 6, 7, 8, 9, 10],
  [0, 4, 2, 1, 3, 5, 6, 7, 8, 9, 10],
  [0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10],
  [0, 4, 3, 1, 2, 5, 6, 7, 8, 9, 10],
  [0, 4, 3, 2, 1, 5, 6, 7, 8, 9, 10],
  [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10],
  [1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10],
  [1, 0, 3, 2, 4, 5, 6, 7, 8, 9, 10],
  [1, 0, 3, 4, 2, 5, 6, 7, 8, 9, 10],
  [1, 0, 4, 2, 3, 5, 6, 7, 8, 9, 10],
  [1, 0, 4, 3, 2, 5, 6, 7, 8, 9, 10],
  [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10],
  [1, 2, 0, 4, 3, 5, 6, 7, 8, 9, 10],
  [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10],
  [1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10],
  [1, 2, 4, 0, 3, 5, 6, 7, 8, 9, 10],
  [1, 2, 4, 3, 0, 5, 6, 7, 8, 9, 10],
  [1, 3, 0, 2, 4, 5, 6, 7, 8, 9, 10],
  [1, 3, 0, 4, 2, 5, 6, 7, 8, 9, 10],
  [1, 3, 2, 0, 4, 5, 6, 7, 8, 9, 10],
  [1, 3, 2, 4, 0, 5, 6, 7, 8, 9, 10],
  [1, 3, 4, 0, 2, 5, 6, 7, 8, 9, 10],
  [1, 3, 4, 2, 0, 5, 6, 7, 8, 9, 10],
  [1, 4, 0, 2, 3, 5, 6, 7, 8, 9, 10],
  [1, 4, 0, 3, 2, 5, 6, 7, 8, 9, 10],
  [1, 4, 2, 0, 3, 5, 6, 7, 8, 9, 10],
  [1, 4, 2, 3, 0, 5, 6, 7, 8, 9, 10],
  [1, 4, 3, 0, 2, 5, 6, 7, 8, 9, 10],
  [1, 4, 3, 2, 0, 5, 6, 7, 8, 9, 10],
  [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10],
  [2, 0, 1, 4, 3, 5, 6, 7, 8, 9, 10],
  [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10],
  [2, 0, 3, 4, 1, 5, 6, 7, 8, 9, 10],
  [2, 0, 4, 1, 3, 5, 6, 7, 8, 9, 10],
  [2, 0, 4, 3, 1, 5, 6, 7, 8, 9, 10],
  [2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10],
  [2, 1, 0, 4, 3, 5, 6, 7, 8, 9, 10],
  [2, 1, 3, 0, 4, 5, 6, 7, 8, 9, 10],
  [2, 1, 3, 4, 0, 5, 6, 7, 8, 9, 10],
  [2, 1, 4, 0, 3, 5, 6, 7, 8, 9, 10],
  [2, 1, 4, 3, 0, 5, 6, 7, 8, 9, 10],
  [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10],
  [2, 3, 0, 4, 1, 5, 6, 7, 8, 9, 10],
  [2, 3, 1, 0, 4, 5, 6, 7, 8, 9, 10],
  [2, 3, 1, 4, 0, 5, 6, 7, 8, 9, 10],
  [2, 3, 4, 0, 1, 5, 6, 7, 8, 9, 10],
  [2, 3, 4, 1, 0, 5, 6, 7, 8, 9, 10],
  [2, 4, 0, 1, 3, 5, 6, 7, 8, 9, 10],
  [2, 4, 0, 3, 1, 5, 6, 7, 8, 9, 10],
  [2, 4, 1, 0, 3, 5, 6, 7, 8, 9, 10],
  [2, 4, 1, 3, 0, 5, 6, 7, 8, 9, 10],
  [2, 4, 3, 0, 1, 5, 6, 7, 8, 9, 10],
  [2, 4, 3, 1, 0, 5, 6, 7, 8, 9, 10],
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10],
  [3, 0, 1, 4, 2, 5, 6, 7, 8, 9, 10],
  [3, 0, 2, 1, 4, 5, 6, 7, 8, 9, 10],
  [3, 0, 2, 4, 1, 5, 6, 7, 8, 9, 10],
  [3, 0, 4, 1, 2, 5, 6, 7, 8, 9, 10],
  [3, 0, 4, 2, 1, 5, 6, 7, 8, 9, 10],
  [3, 1, 0, 2, 4, 5, 6, 7, 8, 9, 10],
  [3, 1, 0, 4, 2, 5, 6, 7, 8, 9, 10],
  [3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10],
  [3, 1, 2, 4, 0, 5, 6, 7, 8, 9, 10],
  [3, 1, 4, 0, 2, 5, 6, 7, 8, 9, 10],
  [3, 1, 4, 2, 0, 5, 6, 7, 8, 9, 10],
  [3, 2, 0, 1, 4, 5, 6, 7, 8, 9, 10],
  [3, 2, 0, 4, 1, 5, 6, 7, 8, 9, 10],
  [3, 2, 1, 0, 4, 5, 6, 7, 8, 9, 10],
  [3, 2, 1, 4, 0, 5, 6, 7, 8, 9, 10],
  [3, 2, 4, 0, 1, 5, 6, 7, 8, 9, 10],
  [3, 2, 4, 1, 0, 5, 6, 7, 8, 9, 10],
  [3, 4, 0, 1, 2, 5, 6, 7, 8, 9, 10],
  [3, 4, 0, 2, 1, 5, 6, 7, 8, 9, 10],
  [3, 4, 1, 0, 2, 5, 6, 7, 8, 9, 10],
  [3, 4, 1, 2, 0, 5, 6, 7, 8, 9, 10],
  [3, 4, 2, 0, 1, 5, 6, 7, 8, 9, 10],
  [3, 4, 2, 1, 0, 5, 6, 7, 8, 9, 10],
  [4, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10],
  [4, 0, 1, 3, 2, 5, 6, 7, 8, 9, 10],
  [4, 0, 2, 1, 3, 5, 6, 7, 8, 9, 10],
  [4, 0, 2, 3, 1, 5, 6, 7, 8, 9, 10],
  [4, 0, 3, 1, 2, 5, 6, 7, 8, 9, 10],
  [4, 0, 3, 2, 1, 5, 6, 7, 8, 9, 10],
  [4, 1, 0, 2, 3, 5, 6, 7, 8, 9, 10],
  [4, 1, 0, 3, 2, 5, 6, 7, 8, 9, 10],
  [4, 1, 2, 0, 3, 5, 6, 7, 8, 9, 10],
  [4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10],
  [4, 1, 3, 0, 2, 5, 6, 7, 8, 9, 10],
  [4, 1, 3, 2, 0, 5, 6, 7, 8, 9, 10],
  [4, 2, 0, 1, 3, 5, 6, 7, 8, 9, 10],
  [4, 2, 0, 3, 1, 5, 6, 7, 8, 9, 10],
  [4, 2, 1, 0, 3, 5, 6, 7, 8, 9, 10],
  [4, 2, 1, 3, 0, 5, 6, 7, 8, 9, 10],
  [4, 2, 3, 0, 1, 5, 6, 7, 8, 9, 10],
  [4, 2, 3, 1, 0, 5, 6, 7, 8, 9, 10],
  [4, 3, 0, 1, 2, 5, 6, 7, 8, 9, 10],
  [4, 3, 0, 2, 1, 5, 6, 7, 8, 9, 10],
  [4, 3, 1, 0, 2, 5, 6, 7, 8, 9, 10],
  [4, 3, 1, 2, 0, 5, 6, 7, 8, 9, 10],
  [4, 3, 2, 0, 1, 5, 6, 7, 8, 9, 10],
  [4, 3, 2, 1, 0, 5, 6, 7, 8, 9, 10]]

private theorem sixTriplePermutations_valid :
    ∀ p∈sixTriplePermutations, shapeOrbitValid sixLargeShape p ∧ rewireFn p (5 : Fin 11)=5 := by
  decide +kernel

private theorem sixTriplePermutations_normalize : ∀ a b c : Fin 5,
    a≠b → a≠c → b≠c →
    ∃ p∈sixTriplePermutations,
      rewireFn p (sixLargeSlot a)=2 ∧ rewireFn p (sixLargeSlot b)=3 ∧
      rewireFn p (sixLargeSlot c)=4 := by decide +kernel

private theorem sixTriple_mask_score_rewire (p : MaskRewire 11) (valid : rewireValid p)
    (i : Fin 11) (a : ℕ) (ha : a<2^11) :
    singletonMaskScore (rewireFn p i) (rewireMask p a)=singletonMaskScore i a := by
  unfold singletonMaskScore
  rw [rewire_rank p valid a ha,rewire_mask_bit p valid a i]

/-- A six-ten-set large shape with three negative optional upper scores
cannot be a counterexample, using the ten-point inequality. Thus
only one or two negative upper scores remain in this shape. -/
theorem cardinalityWeighted_eleven_six_large_triple_negative
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape=sixLargeShape)
    (a b c : Fin 5) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (na : (∑ m∈(F.image E.f).filter (fun q => q.testBit 5=true),singletonMaskScore (sixLargeSlot a) m)<0)
    (nb : (∑ m∈(F.image E.f).filter (fun q => q.testBit 5=true),singletonMaskScore (sixLargeSlot b) m)<0)
    (nc : (∑ m∈(F.image E.f).filter (fun q => q.testBit 5=true),singletonMaskScore (sixLargeSlot c) m)<0)
    (small : ∀ J : Finset (Finset V), (∃ A∈J,A.Nonempty) →
      (∀ A∈J,∀ B∈J,A∪B∈J) → (J.biUnion id).card≤10 →
      ∃ x : V, (∑ A∈J.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈J.filter (fun A => x∈A), A.card) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  classical
  obtain ⟨p,pL,pa,pb,pc⟩ := sixTriplePermutations_normalize a b c ab ac bc
  obtain ⟨pv,keep⟩ := sixTriplePermutations_valid p pL
  have vp : shapeOrbitValid E.shape p := sh.symm ▸ pv
  let D := orbitEncoding E p vp
  have ds : D.shape=sixLargeShape := (orbitEncoding_shape E p vp).trans sh
  let M := (F.image E.f).filter (fun q => q.testBit 5=true)
  let N := (F.image D.f).filter (fun q => q.testBit 5=true)
  have same (A : Finset V) : (D.f A).testBit 5=(E.f A).testBit 5 := by
    have h := rewire_mask_bit p vp.1.1 (E.f A) (5 : Fin 11)
    rw [keep] at h
    exact h
  have eq : N=M.image (rewireMask p) := by
    ext m
    constructor
    · intro mn
      obtain ⟨aN,bit⟩ := mem_filter.mp mn
      obtain ⟨A,aF,hm⟩ := mem_image.mp aN
      have v : (E.f A).testBit 5=true := (same A).symm ▸ (hm.symm ▸ bit)
      exact mem_image.mpr ⟨E.f A,mem_filter.mpr ⟨mem_image_of_mem _ aF,v⟩,
        (orbitEncoding_f E p vp A).symm.trans hm⟩
    · intro mn
      obtain ⟨t,tM,hm⟩ := mem_image.mp mn
      obtain ⟨tI,t5⟩ := mem_filter.mp tM
      obtain ⟨A,aF,ht⟩ := mem_image.mp tI
      have raw : D.f A=m := (orbitEncoding_f E p vp A).trans
        ((congrArg (rewireMask p) ht).trans hm)
      have v : (D.f A).testBit 5=true := (same A).trans (ht.symm ▸ t5)
      exact mem_filter.mpr ⟨mem_image.mpr ⟨A,aF,raw⟩,raw ▸ v⟩
  have lim (m : ℕ) (hm : m∈M) : m<2^11 := by
    obtain ⟨A,aF,rfl⟩ := mem_image.mp (mem_filter.mp hm).1
    exact E.bound A
  have scoreEq (i : Fin 11) :
      (∑ m∈N,singletonMaskScore (rewireFn p i) m)=∑ m∈M,singletonMaskScore i m := by
    rw [eq,sum_image (fun m hm n hn h => rewire_inj p vp.1.1 (lim _ hm) (lim _ hn) h)]
    exact sum_congr rfl (fun m hm => sixTriple_mask_score_rewire p vp.1.1 i m (lim m hm))
  refine cardinalityWeighted_eleven_six_large_triple_normalized D htop hU hsub hu hmin ds ?_ small
  intro i
  change (∑ m∈N,singletonMaskScore (sixLargeSlot ⟨i.val+2,by omega⟩) m)<0
  rcases (show i=0∨i=1∨i=2 by omega) with rfl|rfl|rfl
  · change (∑ m∈N,singletonMaskScore (2 : Fin 11) m)<0
    rw [←pa,scoreEq]
    exact na
  · change (∑ m∈N,singletonMaskScore (3 : Fin 11) m)<0
    rw [←pb,scoreEq]
    exact nb
  · change (∑ m∈N,singletonMaskScore (4 : Fin 11) m)<0
    rw [←pc,scoreEq]
    exact nc

#print axioms cardinalityWeighted_eleven_six_large_triple_negative
end UnionClosedBoundary.FiniteMask
