import CardinalityEightDirectRankCredit

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Total weighted contribution restricted to a subset of the universe. -/
theorem restricted_contribution (D A : Finset V) :
    (∑ k ∈ D, contribution k A) =
      (2 * (A.card : ℤ) + 1) * (A ∩ D).card - ((A.card : ℤ) + 1) * D.card := by
  classical
  rw [← sum_filter_add_sum_filter_not D (fun k => k ∈ A)]
  have hp : ∀ k ∈ D.filter (fun k => k ∈ A), contribution k A = (A.card : ℤ) := by
    intro k hk
    simp [contribution,(mem_filter.mp hk).2]
  have hn : ∀ k ∈ D.filter (fun k => k ∉ A), contribution k A = -(A.card : ℤ)-1 := by
    intro k hk
    simp [contribution,(mem_filter.mp hk).2]
  have hpos : D.filter (fun k => k ∈ A) = A ∩ D := by ext k; simp [and_comm]
  have hneg : D.filter (fun k => k ∉ A) = D \ (A ∩ D) := by
    ext k
    by_cases hk : k ∈ D <;> simp [hk]
  rw [sum_congr rfl hp,sum_congr rfl hn,hpos,hneg,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,card_sdiff_of_subset inter_subset_right,
    Int.ofNat_sub (card_le_card (inter_subset_right : A ∩ D ⊆ D))]
  ring

/-- Twelve quartics on a fixed sextic force all six of its quintics. -/
theorem twelve_quartics_inside_force_quintics
    (F : Finset (Finset V)) (D : Finset V) (hD : D.card = 6)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hq : 12 ≤ (F.filter (fun A => A.card = 4)).card)
    (hqin : ∀ A ∈ F, A.card = 4 → A ⊆ D) :
    D.powersetCard 5 ⊆ F := by
  classical
  let Q := F.filter (fun A => A.card = 4)
  change 12 ≤ Q.card at hq
  intro A hA
  obtain ⟨haD,ha5⟩ := mem_powersetCard.mp hA
  let B := A.powersetCard 4
  have hB5 : B.card = 5 := by rw [card_powersetCard,ha5]; decide
  have subQ : Q ⊆ D.powersetCard 4 := fun X hx => mem_powersetCard.mpr
    ⟨hqin X (mem_filter.mp hx).1 (mem_filter.mp hx).2,(mem_filter.mp hx).2⟩
  have subB : B ⊆ D.powersetCard 4 := fun X hx => mem_powersetCard.mpr
    ⟨(mem_powersetCard.mp hx).1.trans haD,(mem_powersetCard.mp hx).2⟩
  have hle := card_le_card (union_subset subQ subB)
  rw [card_powersetCard,hD] at hle
  change (Q ∪ B).card ≤ 15 at hle
  have hI := card_union_add_card_inter Q B
  obtain ⟨X,hX,Y,hY,hXY⟩ := one_lt_card.mp (show 1 < (Q ∩ B).card by omega)
  obtain ⟨hXQ,hXB⟩ := mem_inter.mp hX
  obtain ⟨hYQ,hYB⟩ := mem_inter.mp hY
  obtain ⟨hXA,hX4⟩ := mem_powersetCard.mp hXB
  obtain ⟨hYA,hY4⟩ := mem_powersetCard.mp hYB
  have hEq : X ∪ Y = A := eq_of_subset_of_card_le (union_subset hXA hYA) (by
    by_contra! hn
    have eX : X = X ∪ Y := eq_of_subset_of_card_le subset_union_left (by omega)
    have eY : Y = X ∪ Y := eq_of_subset_of_card_le subset_union_right (by omega)
    exact hXY (eX.trans eY.symm))
  exact hEq ▸ hu X (mem_filter.mp hXQ).1 Y (mem_filter.mp hYQ).1

/-- The score restricted to the sextic proves the inequality through fifteen
triples whenever at least twelve quartics all lie in that sextic. -/
theorem cardinalityWeighted_eight_dense_six
    (F : Finset (Finset V)) (U D : Finset V)
    (htop : U ∈ F) (hU : U.card = 8) (hdF : D ∈ F) (hd : D.card = 6)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (ht : (F.filter (fun A => A.card = 3)).card ≤ 15)
    (hq : 12 ≤ (F.filter (fun A => A.card = 4)).card)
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
  have hI : 6 ≤ I.card := by
    have h := twelve_quartics_inside_force_quintics F D hd hu hq hqin
    have hi : D.powersetCard 5 ⊆ I := fun A ha =>
      mem_filter.mpr ⟨h ha,(mem_powersetCard.mp ha).2,(mem_powersetCard.mp ha).1⟩
    have cc := card_le_card hi
    rw [card_powersetCard,hd] at cc
    exact cc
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
      (if A.card = 0 then -6 else 0) + (if A.card = 3 then -17 else 0) +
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
    · simp [j]; omega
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
  change (48 : ℤ)+36+(Z.card : ℤ)*(-6)+(T.card : ℤ)*(-17)+(Q.card : ℤ)*6+
    (I.card : ℤ)*19+(B.card : ℤ)*(-3)+(E.card : ℤ)*27 ≤ ∑ A ∈ F, w A at sumlow
  have zt : (T.card : ℤ) ≤ 15 := by exact_mod_cast ht
  have zq : (12 : ℤ) ≤ Q.card := by exact_mod_cast hq
  have ze : (2 : ℤ) ≤ E.card := by exact_mod_cast he
  have zi : (6 : ℤ) ≤ I.card := by exact_mod_cast hI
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

#print axioms cardinalityWeighted_eight_dense_six
end UnionClosedBoundary
