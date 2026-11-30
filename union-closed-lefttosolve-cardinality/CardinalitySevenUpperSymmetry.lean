import CardinalitySevenUpperNoFive
import CardinalityFiniteOmissionOrbit

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 512

private def selectFive (a b c d e i : Fin 6) : Fin 6 :=
  if i=a then 0 else if i=b then 1 else if i=c then 2 else if i=d then 3 else if i=e then 4 else 5

private def fiveRewire (a b c d e : Fin 6) : MaskRewire 6 :=
  List.ofFn (selectFive a b c d e)

private theorem fiveRewire_table : ∀ a b c d e : Fin 6,
    (a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧ a≠e ∧ b≠e ∧ c≠e ∧ d≠e) →
    rewireFits sevenUpperKnown sevenUpperKnown (fiveRewire a b c d e) ∧
      rewireFn (fiveRewire a b c d e) a=0 ∧ rewireFn (fiveRewire a b c d e) b=1 ∧
      rewireFn (fiveRewire a b c d e) c=2 ∧ rewireFn (fiveRewire a b c d e) d=3 ∧ rewireFn (fiveRewire a b c d e) e=4 := by
  decide +kernel

private theorem rank6_quick : ∀ a : Fin 64, rank10Quick a.val = rank 6 a.val := by
  decide +kernel

private theorem score_rewire (p : MaskRewire 6) (valid : rewireValid p)
    (i : Fin 6) (a : ℕ) (ha : a<64) :
    sevenUpperScore (rewireFn p i).val (rewireMask p a) = sevenUpperScore i.val a := by
  have l : rewireMask p a<64 := rewire_bound p a
  unfold sevenUpperScore
  rw [rank6_quick ⟨rewireMask p a,l⟩,rank6_quick ⟨a,ha⟩,rewire_rank p valid a ha,
    rewire_mask_bit p valid a i]

/-- In the upper slice of the largest seven-coatom profile, at least one
of any five distinct optional points has nonnegative upper score. -/
theorem sevenUpper_no_five_negative (S : Finset ℕ)
    (lim : ∀ a∈S, a<64)
    (closure : ∀ a∈S, ∀ b∈S, a|||b∈S)
    (known : ∀ a∈sevenUpperKnown, a∈S)
    (a b c d e : Fin 6)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) (ae : a≠e) (be : b≠e) (ce : c≠e) (de : d≠e) :
    ∃ i ∈ ({a,b,c,d,e} : Finset (Fin 6)), 0 ≤ ∑ m∈S, sevenUpperScore i.val m := by
  classical
  let p := fiveRewire a b c d e
  let T := S.image (rewireMask p)
  obtain ⟨⟨valid, key⟩,ea,eb,ec,ed,ee⟩ := fiveRewire_table a b c d e ⟨ab,ac,ad,bc,bd,cd,ae,be,ce,de⟩
  change rewireValid p at valid
  have lt (m : ℕ) (mT : m∈T) : m<64 := by
    obtain ⟨l,_,rfl⟩ := mem_image.mp mT
    exact rewire_bound p l
  have ht (u : ℕ) (uT : u∈T) (v : ℕ) (vT : v∈T) : u|||v∈T := by
    obtain ⟨x,xS,rfl⟩ := mem_image.mp uT
    obtain ⟨y,yS,rfl⟩ := mem_image.mp vT
    exact mem_image.mpr ⟨x|||y,closure x xS y yS,rewire_union p x y⟩
  have kt (m : ℕ) (mK : m∈sevenUpperKnown) : m∈T := by
    have w : m∈(sevenUpperKnown.map (rewireMask p)).toFinset := key.symm ▸ List.mem_toFinset.mpr mK
    obtain ⟨r,rK,e⟩ := List.mem_map.mp (List.mem_toFinset.mp w)
    exact mem_image.mpr ⟨r,known r rK,e⟩
  have compare (i : Fin 6) :
      (∑ m∈T, sevenUpperScore (rewireFn p i).val m) = ∑ m∈S, sevenUpperScore i.val m := by
    rw [show T=S.image (rewireMask p) by rfl,
      sum_image (fun x xS y yS eq => rewire_inj p valid (lim x xS) (lim y yS) eq)]
    exact sum_congr rfl (fun m mS => score_rewire p valid i m (lim m mS))
  obtain ⟨i,good⟩ := sevenUpper_five_not_all_negative T lt ht kt
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl
  · refine ⟨a,by simp,?_⟩
    rw [←compare a,show rewireFn p a=0 from ea]
    exact good
  · refine ⟨b,by simp,?_⟩
    rw [←compare b,show rewireFn p b=1 from eb]
    exact good
  · refine ⟨c,by simp,?_⟩
    rw [←compare c,show rewireFn p c=2 from ec]
    exact good
  · refine ⟨d,by simp,?_⟩
    rw [←compare d,show rewireFn p d=3 from ed]
    exact good
  · refine ⟨e,by simp,?_⟩
    rw [←compare e,show rewireFn p e=4 from ee]
    exact good

/-- The bound of four negative optional points is sharp for the upper
slice on its own, regardless of whether its lower slice can fail. -/
theorem sevenUpper_four_negative_example :
    ∃ S : Finset ℕ, (∀ a∈S, a<64) ∧ (∀ a∈S, ∀ b∈S, a|||b∈S) ∧
      (∀ a∈sevenUpperKnown, a∈S) ∧
      (∀ i : Fin 4, (∑ m∈S, sevenUpperScore i.val m) = -1) := by
  refine ⟨{0,16,21,31,32,42,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63}, ?_⟩
  decide +kernel

#print axioms sevenUpper_four_negative_example
#print axioms sevenUpper_no_five_negative
end UnionClosedBoundary.FiniteMask
