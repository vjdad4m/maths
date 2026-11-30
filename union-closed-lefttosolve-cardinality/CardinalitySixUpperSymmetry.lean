import CardinalitySixUpperNoFour
import CardinalityFiniteOmissionOrbit

namespace UnionClosedBoundary.FiniteMask
open Finset

private def selectFour (a b c d i : Fin 5) : Fin 5 :=
  if i=a then 0 else if i=b then 1 else if i=c then 2 else if i=d then 3 else 4

private def fourRewire (a b c d : Fin 5) : MaskRewire 5 :=
  List.ofFn (selectFour a b c d)

private theorem fourRewire_table : ∀ a b c d : Fin 5,
    a≠b → a≠c → a≠d → b≠c → b≠d → c≠d →
    rewireFits sixUpperKnown sixUpperKnown (fourRewire a b c d) ∧
      rewireFn (fourRewire a b c d) a=0 ∧ rewireFn (fourRewire a b c d) b=1 ∧
      rewireFn (fourRewire a b c d) c=2 ∧ rewireFn (fourRewire a b c d) d=3 := by
  decide +kernel

private theorem rank5_quick : ∀ a : Fin 32, rank10Quick a.val = rank 5 a.val := by
  decide +kernel

private theorem score_rewire (p : MaskRewire 5) (valid : rewireValid p)
    (i : Fin 5) (a : ℕ) (ha : a<32) :
    sixUpperScore (rewireFn p i).val (rewireMask p a) = sixUpperScore i.val a := by
  have l : rewireMask p a<32 := rewire_bound p a
  unfold sixUpperScore
  rw [rank5_quick ⟨rewireMask p a,l⟩,rank5_quick ⟨a,ha⟩,rewire_rank p valid a ha,
    rewire_mask_bit p valid a i]

/-- In the upper slice of the largest six-coatom profile, at least one
of any four distinct optional points has nonnegative upper score. -/
theorem sixUpper_no_four_negative (S : Finset ℕ)
    (lim : ∀ a∈S, a<32)
    (closure : ∀ a∈S, ∀ b∈S, a|||b∈S)
    (known : ∀ a∈sixUpperKnown, a∈S)
    (a b c d : Fin 5)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) :
    ∃ i ∈ ({a,b,c,d} : Finset (Fin 5)), 0 ≤ ∑ m∈S, sixUpperScore i.val m := by
  classical
  let p := fourRewire a b c d
  let T := S.image (rewireMask p)
  obtain ⟨⟨valid, key⟩,ea,eb,ec,ed⟩ := fourRewire_table a b c d ab ac ad bc bd cd
  change rewireValid p at valid
  have lt (m : ℕ) (mT : m∈T) : m<32 := by
    obtain ⟨l,_,rfl⟩ := mem_image.mp mT
    exact rewire_bound p l
  have ht (u : ℕ) (uT : u∈T) (v : ℕ) (vT : v∈T) : u|||v∈T := by
    obtain ⟨x,xS,rfl⟩ := mem_image.mp uT
    obtain ⟨y,yS,rfl⟩ := mem_image.mp vT
    exact mem_image.mpr ⟨x|||y,closure x xS y yS,rewire_union p x y⟩
  have kt (m : ℕ) (mK : m∈sixUpperKnown) : m∈T := by
    have w : m∈(sixUpperKnown.map (rewireMask p)).toFinset := key.symm ▸ List.mem_toFinset.mpr mK
    obtain ⟨r,rK,e⟩ := List.mem_map.mp (List.mem_toFinset.mp w)
    exact mem_image.mpr ⟨r,known r rK,e⟩
  have compare (i : Fin 5) :
      (∑ m∈T, sixUpperScore (rewireFn p i).val m) = ∑ m∈S, sixUpperScore i.val m := by
    rw [show T=S.image (rewireMask p) by rfl,
      sum_image (fun x xS y yS eq => rewire_inj p valid (lim x xS) (lim y yS) eq)]
    exact sum_congr rfl (fun m mS => score_rewire p valid i m (lim m mS))
  obtain ⟨i,good⟩ := sixUpper_four_not_all_negative T lt ht kt
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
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

#print axioms sixUpper_no_four_negative
end UnionClosedBoundary.FiniteMask
