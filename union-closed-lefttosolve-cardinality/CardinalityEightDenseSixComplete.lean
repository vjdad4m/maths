import CardinalityEightDenseSixTriples
import CardinalityEightElevenQuarticsSix

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- When eleven or more quartics share a six-point core, the inequality
holds with no cap on triples or seven-sets. -/
theorem cardinalityWeighted_eight_dense_six_complete
    (F : Finset (Finset V)) (U D : Finset V)
    (htop : U ∈ F) (hU : U.card = 8) (hdF : D ∈ F) (hd : D.card = 6)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hq : 11 ≤ (F.filter (fun A => A.card = 4)).card)
    (hqin : ∀ A ∈ F, A.card = 4 → A ⊆ D) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let w (A : Finset V) : ℤ := ∑ x ∈ D, contribution x A
  let I := F.filter (fun A => A.card = 5 ∧ A ⊆ D)
  let B := F.filter (fun A => A.card = 5 ∧ (A ∩ D).card = 3)
  let T := F.filter (fun A => A.card = 3)
  let N := F.filter (fun A => A.card = 3 ∧ ¬ A ⊆ D)
  let Q := F.filter (fun A => A.card = 4)
  let E := F.filter (fun A => A.card = 7)
  let Z := F.filter (fun A => A.card = 0)
  have hDU := hsub D hdF
  obtain ⟨ht,hN⟩ := eight_dense_six_triple_caps F U D hU hd hDU hsub hu hqin
  have hI : 5 ≤ I.card := by
    let F' := F.filter (fun A => A ⊆ D)
    have hu' (A : Finset V) (hA : A ∈ F') (B : Finset V) (hB : B ∈ F') : A ∪ B ∈ F' := by
      obtain ⟨ha,hda⟩ := mem_filter.mp hA
      obtain ⟨hb,hdb⟩ := mem_filter.mp hB
      exact mem_filter.mpr ⟨hu A ha B hb,union_subset hda hdb⟩
    have hq' : F'.filter (fun A => A.card = 4) = Q := by
      ext A
      simp only [F',Q,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hqin A h.1 h.2⟩,h.2⟩⟩
    have hI' : F'.filter (fun A => A.card = 5) = I := by
      ext A
      simp only [F',I,mem_filter]
      tauto
    rw [← hI']
    exact eleven_quartics_inside_force_five_quintics F' D hd hu' (by rwa [hq'])
      (fun A hA _ => (mem_filter.mp hA).2)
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
      (if A.card = 3 ∧ ¬ A ⊆ D then -14 else 0) +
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
    · by_cases hAD : A ⊆ D
      · have hi := (hIiff.mp hAD).trans j
        simp [j,hAD,hi]
      · simp [j,hAD]; omega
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
    sum_add_distrib,sum_add_distrib] at sumlow
  simp only [← sum_filter,fU,fD,sum_const,nsmul_eq_mul,card_singleton,Int.ofNat_one,one_mul] at sumlow
  change (48 : ℤ)+36+(Z.card : ℤ)*(-6)+(T.card : ℤ)*(-3)+(N.card : ℤ)*(-14)+(Q.card : ℤ)*6+
    (I.card : ℤ)*19+(B.card : ℤ)*(-3)+(E.card : ℤ)*27 ≤ ∑ A ∈ F, w A at sumlow
  have zt : (T.card : ℤ) ≤ 27 := by exact_mod_cast ht
  have zq : (11 : ℤ) ≤ Q.card := by exact_mod_cast hq
  have ze : (0 : ℤ) ≤ E.card := Int.natCast_nonneg _
  have zn : (N.card : ℤ) ≤ 7 := by exact_mod_cast hN
  have zi : (5 : ℤ) ≤ I.card := by exact_mod_cast hI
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

#print axioms cardinalityWeighted_eight_dense_six_complete
end UnionClosedBoundary
