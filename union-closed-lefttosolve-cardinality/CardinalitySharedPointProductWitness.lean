import CardinalitySharedPointUnionStatus

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem union_join_inj
    (D K : Finset (Finset V)) (U W : Finset V) (sep : Disjoint U W)
    (dU : ∀ A∈D,A⊆U) (kW : ∀ B∈K,B⊆W) :
    Set.InjOn (fun p : Finset V × Finset V => p.1∪p.2)
      (↑(D ×ˢ K) : Set (Finset V × Finset V)) := by
  intro a ha b hb e
  obtain ⟨l,r⟩ := mem_product.mp ha
  obtain ⟨l',r'⟩ := mem_product.mp hb
  obtain ⟨left,right⟩ := union_parts_unique sep (dU _ l) (kW _ r) (dU _ l') (kW _ r') e
  exact Prod.ext left right

private theorem card_union_product_exact
    (D K : Finset (Finset V)) (U W : Finset V) (sep : Disjoint U W)
    (dU : ∀ A∈D,A⊆U) (kW : ∀ B∈K,B⊆W) :
    (disjointFamilyProduct D K).card=D.card*K.card := by
  unfold disjointFamilyProduct
  rw [card_image_of_injOn (union_join_inj D K U W sep dU kW),card_product]

private def footprintWeightSum (D : Finset (Finset V)) : ℤ :=
  ∑ A∈D,((A.card:ℤ)+1)

private theorem weight_union_product_exact
    (D K : Finset (Finset V)) (U W : Finset V) (sep : Disjoint U W)
    (dU : ∀ A∈D,A⊆U) (kW : ∀ B∈K,B⊆W) :
    footprintWeightSum (disjointFamilyProduct D K)=
      (K.card:ℤ)*footprintWeightSum D + (∑ B∈K,(B.card:ℤ))*(D.card:ℤ) := by
  classical
  unfold footprintWeightSum disjointFamilyProduct
  rw [sum_image (union_join_inj D K U W sep dU kW),sum_product]
  have step (A : Finset V) (a : A∈D) :
      (∑ B∈K,(((A∪B).card:ℤ)+1))=
        (K.card:ℤ)*((A.card:ℤ)+1)+(∑ B∈K,(B.card:ℤ)) := by
    have changeSum (B : Finset V) (b : B∈K) :
        ((A∪B).card:ℤ)+1=(A.card:ℤ)+1+(B.card:ℤ) := by
      rw [card_union_of_disjoint (sep.mono (dU A a) (kW B b)),Nat.cast_add]
      ring
    rw [sum_congr rfl changeSum,sum_add_distrib,sum_const,nsmul_eq_mul]
  rw [sum_congr rfl step,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  ring

/-- If two supports intersect in at most the shared point, ordinary and
cardinality-weighted balance at that point survive a union join.
It is enough for the point to have both balances in just one factor;
the other family is unrestricted. -/
theorem shared_point_double_witness_union_product
    (G J : Finset (Finset V)) (s : V) (U W : Finset V)
    (sep : Disjoint (U.erase s) (W.erase s))
    (gU : ∀ A∈G,A⊆U) (jW : ∀ B∈J,B⊆W)
    (weighted : 0≤score G s) (ordinary : 0≤∑ A∈G,if s∈A then (1:ℤ) else -1) :
    0≤score (disjointFamilyProduct G J) s ∧
      0≤∑ A∈disjointFamilyProduct G J, if s∈A then (1:ℤ) else -1 := by
  classical
  let P := forcedPresentFootprints G s
  let Z := forcedAbsentFootprints G s
  let K := forcedAbsentFootprints J s
  let Joined := disjointFamilyProduct G J
  let Plus := forcedPresentFootprints Joined s
  have pU (A : Finset V) (h : A∈P) : A⊆U.erase s :=
    raisedFootprint_support G s U gU A (mem_sdiff.mp h).1
  have zU (A : Finset V) (h : A∈Z) : A⊆U.erase s :=
    bareFootprint_support G s U gU A (mem_sdiff.mp h).1
  have kW (A : Finset V) (h : A∈K) : A⊆W.erase s :=
    bareFootprint_support J s W jW A (mem_sdiff.mp h).1
  have weightedCmp : footprintWeightSum Z≤footprintWeightSum P := by
    rw [score_eq_weighted_footprint_balance,footprintBalance_by_forced,sub_nonneg] at weighted
    exact weighted
  have countCmp : Z.card≤P.card := by
    rw [ordinary_eq_unweighted_footprint_balance,footprintBalance_by_forced,sub_nonneg] at ordinary
    simp only [sum_const,nsmul_eq_mul,mul_one,Int.ofNat_le] at ordinary
    exact ordinary
  have abs : forcedAbsentFootprints Joined s=disjointFamilyProduct Z K :=
    forced_absent_union_product G J s U W sep gU jW
  have pres : disjointFamilyProduct P K⊆Plus :=
    forced_present_absent_subset_union_product G J s U W sep gU jW
  have weightedProd : footprintWeightSum (disjointFamilyProduct Z K)≤
      footprintWeightSum (disjointFamilyProduct P K) := by
    rw [weight_union_product_exact Z K _ _ sep zU kW,
      weight_union_product_exact P K _ _ sep pU kW]
    exact add_le_add (Int.mul_le_mul_of_nonneg_left weightedCmp (Int.natCast_nonneg _))
      (Int.mul_le_mul_of_nonneg_left (by exact_mod_cast countCmp)
        (sum_nonneg fun _ _ => Int.natCast_nonneg _))
  have cardProd : (disjointFamilyProduct Z K).card≤(disjointFamilyProduct P K).card := by
    rw [card_union_product_exact Z K _ _ sep zU kW,card_union_product_exact P K _ _ sep pU kW]
    exact Nat.mul_le_mul_right _ countCmp
  have posGain : footprintWeightSum (disjointFamilyProduct P K)≤footprintWeightSum Plus :=
    sum_le_sum_of_subset_of_nonneg pres (fun A _ _ => by have h := Int.natCast_nonneg A.card; omega)
  refine ⟨?_,?_⟩
  · change 0≤score Joined s
    rw [score_eq_weighted_footprint_balance,footprintBalance_by_forced,sub_nonneg,abs]
    exact weightedProd.trans posGain
  · change 0≤∑ A∈Joined,if s∈A then (1:ℤ) else -1
    rw [ordinary_eq_unweighted_footprint_balance,footprintBalance_by_forced,sub_nonneg,abs]
    simp only [sum_const,nsmul_eq_mul,mul_one,Int.ofNat_le]
    exact cardProd.trans (card_le_card pres)

#print axioms shared_point_double_witness_union_product

/-- Give a nonnegative additive bonus to each member containing the
shared point. This models expanding a point into a fixed tied block. -/
def scoreWithBlockBonus (F : Finset (Finset V)) (s : V) (bonus : ℤ) : ℤ :=
  score F s+bonus*((raisedFootprints F s).card:ℤ)

theorem shared_point_bonus_double_witness_union_product
    (G J : Finset (Finset V)) (s : V) (U W : Finset V) (bonus : ℤ) (bonusNonneg : 0≤bonus)
    (sep : Disjoint (U.erase s) (W.erase s))
    (gU : ∀ A∈G,A⊆U) (jW : ∀ B∈J,B⊆W)
    (weighted : 0≤scoreWithBlockBonus G s bonus)
    (ordinary : 0≤∑ A∈G,if s∈A then (1:ℤ) else -1) :
    0≤scoreWithBlockBonus (disjointFamilyProduct G J) s bonus ∧
      0≤∑ A∈disjointFamilyProduct G J,if s∈A then (1:ℤ) else -1 := by
  classical
  let P := forcedPresentFootprints G s
  let Z := forcedAbsentFootprints G s
  let K := forcedAbsentFootprints J s
  let Raised := raisedFootprints G s
  let Joined := disjointFamilyProduct G J
  let Plus := forcedPresentFootprints Joined s
  let RaisedJoined := raisedFootprints Joined s
  let t : ℤ := K.card
  let mass : ℤ := ∑ B∈K,(B.card:ℤ)
  have pU (A : Finset V) (h : A∈P) : A⊆U.erase s :=
    raisedFootprint_support G s U gU A (mem_sdiff.mp h).1
  have zU (A : Finset V) (h : A∈Z) : A⊆U.erase s :=
    bareFootprint_support G s U gU A (mem_sdiff.mp h).1
  have kW (A : Finset V) (h : A∈K) : A⊆W.erase s :=
    bareFootprint_support J s W jW A (mem_sdiff.mp h).1
  have rU (A : Finset V) (h : A∈Raised) : A⊆U.erase s :=
    raisedFootprint_support G s U gU A h
  have weightedCmp : footprintWeightSum Z≤footprintWeightSum P+bonus*(Raised.card:ℤ) := by
    unfold scoreWithBlockBonus at weighted
    rw [score_eq_weighted_footprint_balance,footprintBalance_by_forced] at weighted
    change 0≤footprintWeightSum P-footprintWeightSum Z+bonus*(Raised.card:ℤ) at weighted
    omega
  have countCmp : Z.card≤P.card := by
    rw [ordinary_eq_unweighted_footprint_balance,footprintBalance_by_forced,sub_nonneg] at ordinary
    simp only [sum_const,nsmul_eq_mul,mul_one,Int.ofNat_le] at ordinary
    exact ordinary
  have abs : forcedAbsentFootprints Joined s=disjointFamilyProduct Z K :=
    forced_absent_union_product G J s U W sep gU jW
  have pres : disjointFamilyProduct P K⊆Plus :=
    forced_present_absent_subset_union_product G J s U W sep gU jW
  have raise : disjointFamilyProduct Raised K⊆RaisedJoined := by
    intro A a
    obtain ⟨B,b,C,c,rfl⟩ := mem_familyUnionProduct.mp a
    exact raised_merged_left b (Or.inl (mem_sdiff.mp c).1)
  have tnon : 0≤t := Int.natCast_nonneg _
  have mnon : 0≤mass := sum_nonneg (fun _ _ => Int.natCast_nonneg _)
  have posGain : footprintWeightSum (disjointFamilyProduct P K)≤footprintWeightSum Plus :=
    sum_le_sum_of_subset_of_nonneg pres (fun A _ _ => by have h := Int.natCast_nonneg A.card; omega)
  have cardProd : (disjointFamilyProduct Z K).card≤(disjointFamilyProduct P K).card := by
    rw [card_union_product_exact Z K _ _ sep zU kW,card_union_product_exact P K _ _ sep pU kW]
    exact Nat.mul_le_mul_right _ countCmp
  have bonusProd : footprintWeightSum (disjointFamilyProduct Z K)≤
      footprintWeightSum Plus+bonus*(RaisedJoined.card:ℤ) := by
    calc
      _ = t*footprintWeightSum Z+mass*(Z.card:ℤ) :=
        weight_union_product_exact Z K _ _ sep zU kW
      _ ≤ t*(footprintWeightSum P+bonus*(Raised.card:ℤ))+mass*(P.card:ℤ) :=
        add_le_add (Int.mul_le_mul_of_nonneg_left weightedCmp tnon)
          (Int.mul_le_mul_of_nonneg_left (by exact_mod_cast countCmp) mnon)
      _ = footprintWeightSum (disjointFamilyProduct P K)+bonus*((disjointFamilyProduct Raised K).card:ℤ) := by
        rw [weight_union_product_exact P K _ _ sep pU kW,
          card_union_product_exact Raised K _ _ sep rU kW,Nat.cast_mul]
        dsimp [t,mass]
        ring
      _ ≤ _ := add_le_add posGain (Int.mul_le_mul_of_nonneg_left
          (by exact_mod_cast card_le_card raise) bonusNonneg)
  refine ⟨?_,?_⟩
  · change 0≤scoreWithBlockBonus Joined s bonus
    unfold scoreWithBlockBonus
    rw [score_eq_weighted_footprint_balance,footprintBalance_by_forced,abs]
    change 0≤footprintWeightSum Plus-footprintWeightSum (disjointFamilyProduct Z K)+
      bonus*(RaisedJoined.card:ℤ)
    omega
  · change 0≤∑ A∈Joined,if s∈A then (1:ℤ) else -1
    rw [ordinary_eq_unweighted_footprint_balance,footprintBalance_by_forced,sub_nonneg,abs]
    simp only [sum_const,nsmul_eq_mul,mul_one,Int.ofNat_le]
    exact cardProd.trans (card_le_card pres)

#print axioms shared_point_bonus_double_witness_union_product
end UnionClosedBoundary
