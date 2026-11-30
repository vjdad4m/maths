import CardinalityEightTwoSexticCore

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- A six-point core containing all triples and quartics suffices if two
seven-sets are present. No restriction on the number of sextics is needed. -/
theorem cardinalityWeighted_eight_in_one_core
    (F : Finset (Finset V)) (U D : Finset V)
    (htop : U ∈ F) (hU : U.card = 8) (hdF : D ∈ F) (hd : D.card = 6)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (htin : ∀ A ∈ F, A.card = 3 → A ⊆ D)
    (hqin : ∀ A ∈ F, A.card = 4 → A ⊆ D)
    (he : 2 ≤ (F.filter (fun A => A.card = 7)).card) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let w (A : Finset V) : ℤ := ∑ x ∈ D, contribution x A
  let I := F.filter (fun A => A.card = 5 ∧ A ⊆ D)
  let B := F.filter (fun A => A.card = 5 ∧ (A ∩ D).card = 3)
  let T := F.filter (fun A => A.card = 3)
  let Q := F.filter (fun A => A.card = 4)
  let E := F.filter (fun A => A.card = 7)
  let Z := F.filter (fun A => A.card = 0)
  have hDU := hsub D hdF
  have ht : T.card ≤ 20 := by
    have h := card_le_card (show T ⊆ D.powersetCard 3 from fun A ha =>
      mem_powersetCard.mpr ⟨htin A (mem_filter.mp ha).1 (mem_filter.mp ha).2,(mem_filter.mp ha).2⟩)
    rwa [card_powersetCard,hd] at h
  have hB : B.card ≤ 20 := by
    have inj (A : Finset V) (ha : A ∈ B) : A = (A ∩ D) ∪ (U \ D) := by
      obtain ⟨hA,hA5,hI3⟩ := mem_filter.mp ha
      have hun := card_union_add_card_inter A D
      have e : A ∪ D = U := eq_of_subset_of_card_le (union_subset (hsub A hA) hDU) (by omega)
      ext x
      constructor
      · intro hx
        by_cases hxD : x ∈ D
        · exact mem_union_left _ (mem_inter.mpr ⟨hx,hxD⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hsub A hA hx,hxD⟩)
      · intro hx
        rcases mem_union.mp hx with hz|hz
        · exact (mem_inter.mp hz).1
        · exact (mem_union.mp (e.symm ▸ (mem_sdiff.mp hz).1)).resolve_right (mem_sdiff.mp hz).2
    have h := card_le_card_of_injOn (fun A => A ∩ D) (s := B) (t := D.powersetCard 3)
      (fun A ha => mem_powersetCard.mpr ⟨inter_subset_right,(mem_filter.mp ha).2.2⟩)
      (fun A ha B hb he => (inj A ha).trans
        ((congrArg (fun X => X ∪ (U \ D)) he).trans (inj B hb).symm))
    rw [card_powersetCard,hd] at h
    exact h
  have hZ : Z.card ≤ 1 := by
    apply card_le_one.mpr
    intro A ha B hb
    rw [card_eq_zero.mp (mem_filter.mp ha).2,card_eq_zero.mp (mem_filter.mp hb).2]
  have each (A : Finset V) (hA : A ∈ F) :
      (if A = U then 48 else 0) + (if A = D then 36 else 0) +
      (if A.card = 0 then -6 else 0) + (if A.card = 3 then -3 else 0) +
      (if A.card = 4 then 6 else 0) +
      (if A.card = 5 ∧ A ⊆ D then 19 else 0) +
      (if A.card = 5 ∧ (A ∩ D).card = 3 then -3 else 0) +
      (if A.card = 7 then 27 else 0) ≤ w A := by
    have hmax := card_le_card (hsub A hA)
    have hmaxU := card_le_card (union_subset (hsub A hA) hDU)
    have hh := card_union_add_card_inter A D
    have hlow : A.card = 0 ∨ 3 ≤ A.card := by
      by_cases h : A.Nonempty
      · exact Or.inr (hmin A hA h)
      · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h))
    have hIiff : A ⊆ D ↔ (A ∩ D).card = A.card := by
      constructor
      · intro h
        rw [inter_eq_left.mpr h]
      · intro h
        have eql : A ∩ D = A := eq_of_subset_of_card_le inter_subset_left (by omega)
        exact eql ▸ inter_subset_right
    have hac : (A ∩ D).card ≤ A.card := card_le_card inter_subset_left
    have hdc : (A ∩ D).card ≤ D.card := card_le_card inter_subset_right
    dsimp only [w]
    rw [restricted_contribution,hd]
    rw [hU] at hmax hmaxU
    by_cases hAU : A = U
    · subst A
      have hUD : U ≠ D := fun he => by rw [he,hd] at hU; omega
      rw [inter_eq_right.mpr hDU]
      simp [hUD,hd,hU]
    rw [if_neg hAU]
    by_cases hAD : A = D
    · subst A
      simp [hd]
    rw [if_neg hAD]
    have n8 : A.card ≠ 8 := fun h => hAU (eq_of_subset_of_card_le (hsub _ hA) (by omega))
    rcases (show A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨
      A.card = 6 ∨ A.card = 7 by omega) with j|j|j|j|j|j
    · simp [j]
    · have h := inter_eq_left.mpr (htin A hA j)
      simp [j,h]
    · have hh' : A ∩ D = A := inter_eq_left.mpr (hqin A hA j)
      simp [hh',j]
    · have hI3 : 3 ≤ (A ∩ D).card := by omega
      by_cases hs : A ⊆ D
      · have e : (A ∩ D).card = 5 := (hIiff.mp hs).trans j
        simp [j,hs,e]
      · by_cases he : (A ∩ D).card = 3
        · simp [j,hs,he]
        · simp [j,hs,he]; omega
    · simp [j]; omega
    · simp [j]; omega

  have fU : F.filter (fun A => A = U) = {U} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact htop
  have fD : F.filter (fun A => A = D) = {D} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact hdF
  have sumlow := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_add_distrib] at sumlow
  simp only [← sum_filter,fU,fD,sum_const,nsmul_eq_mul,card_singleton,Int.ofNat_one,one_mul] at sumlow
  change (48 : ℤ)+36+(Z.card : ℤ)*(-6)+(T.card : ℤ)*(-3)+(Q.card : ℤ)*6+
    (I.card : ℤ)*19+(B.card : ℤ)*(-3)+(E.card : ℤ)*27 ≤ ∑ A ∈ F, w A at sumlow
  have zt : (T.card : ℤ) ≤ 20 := by exact_mod_cast ht
  have ze : (2 : ℤ) ≤ E.card := by exact_mod_cast he
  have zb : (B.card : ℤ) ≤ 20 := by exact_mod_cast hB
  have zz : (Z.card : ℤ) ≤ 1 := by exact_mod_cast hZ
  have pos : (0 : ℤ) ≤ ∑ A ∈ F, w A := by omega
  have both : (∑ x ∈ D, score F x) = ∑ A ∈ F, w A := by simp only [w,score,sum_comm (s := D)]
  by_contra! hn
  have hm : ∀ x ∈ D, score F x ≤ -1 := by
    intro x _
    exact Int.lt_add_one_iff.mp (by
      have bad := hn x
      have hbad : ¬ 0 ≤ score F x := fun hx => (not_le_of_gt bad) ((score_nonneg_iff F x).mp hx)
      omega)
  have all := sum_le_sum hm
  rw [both,sum_const,nsmul_eq_mul,hd] at all
  omega

/-- Complete eight-point branch with at most two sextics. -/
theorem cardinalityWeighted_eight_at_most_two_sixes
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hs : (F.filter (fun A => A.card = 6)).card ≤ 2) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  by_cases h1 : (F.filter (fun A => A.card = 6)).card ≤ 1
  · exact cardinalityWeighted_eight_at_most_one_six F U htop hU hsub hu hmin h1
  by_cases ht : (F.filter (fun A => A.card = 3)).card ≤ 14
  · exact cardinalityWeighted_eight_at_most_fourteen_triples F U htop hU hsub hu hmin ht
  by_cases he : (F.filter (fun A => A.card = 7)).card ≤ 1
  · exact cardinalityWeighted_eight_at_most_one_seven F U htop hU hsub hu hmin he
  obtain ⟨D,hD,hd,hT,hQ⟩ := eight_two_sextic_core F U hU hsub hu (by omega) (by omega)
  exact cardinalityWeighted_eight_in_one_core F U D htop hU hD hd hsub hmin hT hQ (by omega)

#print axioms cardinalityWeighted_eight_in_one_core
#print axioms cardinalityWeighted_eight_at_most_two_sixes
end UnionClosedBoundary
