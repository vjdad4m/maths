import CardinalityEightThreeSexticComplete

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- On eight points, a seven-point support for all triples, quartics, and
sextics gives a stronger average than averaging over the entire ground set. -/
theorem cardinalityWeighted_eight_seven_point_support
    (F : Finset (Finset V)) (U D : Finset V)
    (htop : U ∈ F) (hU : U.card = 8) (hD : D.card = 7) (hDU : D ⊆ U)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hS : 4 ≤ (F.filter (fun A => A.card = 6)).card)
    (hE : 2 ≤ (F.filter (fun A => A.card = 7)).card)
    (hDall : ∀ A ∈ F, A.card = 3 ∨ A.card = 4 ∨ A.card = 6 → A ⊆ D) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let T := F.filter (fun A => A.card = 3)
  let S := F.filter (fun A => A.card = 6)
  let E := F.filter (fun A => A.card = 7)
  let Z := F.filter (fun A => A.card = 0)
  let w (A : Finset V) : ℤ := ∑ k ∈ D, contribution k A
  change 4 ≤ S.card at hS
  have hTc : T.card ≤ 35 := by
    have hc := card_le_card (show T ⊆ D.powersetCard 3 from fun A ha =>
      mem_powersetCard.mpr ⟨hDall _ (mem_filter.mp ha).1 (Or.inl (mem_filter.mp ha).2),
        (mem_filter.mp ha).2⟩)
    rwa [card_powersetCard,hD] at hc
  have hDF : D ∈ F := by
    obtain ⟨A,hA,B,hB,hneq⟩ := one_lt_card.mp (show 1 < S.card by omega)
    obtain ⟨haF,ha6⟩ := mem_filter.mp hA
    obtain ⟨hbF,hb6⟩ := mem_filter.mp hB
    have hAD := hDall _ haF (Or.inr (Or.inr ha6))
    have hBD := hDall _ hbF (Or.inr (Or.inr hb6))
    have he : A ∪ B = D := by
      apply eq_of_subset_of_card_le (union_subset hAD hBD)
      by_contra! h
      have e1 : A = A ∪ B := eq_of_subset_of_card_le subset_union_left (by omega)
      have e2 : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (by omega)
      exact hneq (e1.trans e2.symm)
    exact he ▸ hu A haF B hbF
  have hZ : Z.card ≤ 1 :=
    card_le_one.mpr (fun A ha B hb => by
      rw [card_eq_zero.mp (mem_filter.mp ha).2,card_eq_zero.mp (mem_filter.mp hb).2])
  have each (A : Finset V) (hA : A ∈ F) :
      (if A = U then 56 else 0) + (if A = D then 15 else 0) +
      (if A.card = 0 then -7 else 0) + (if A.card = 3 then -7 else 0) +
      (if A.card = 6 then 29 else 0) + (if A.card = 7 then 34 else 0) ≤ w A := by
    have hmax := card_le_card (hsub A hA)
    have hmaxU := card_le_card (union_subset (hsub A hA) hDU)
    have hh := card_union_add_card_inter A D
    have hlow : A.card = 0 ∨ 3 ≤ A.card := by
      by_cases hn : A.Nonempty
      · exact Or.inr (hmin A hA hn)
      · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn))
    dsimp only [w]
    rw [restricted_contribution,hD]
    rw [hU] at hmax hmaxU
    by_cases haU : A = U
    · subst A
      have hUD : U ≠ D := fun h => by rw [h,hD] at hU; omega
      rw [inter_eq_right.mpr hDU]
      simp [hUD,hD,hU]
    rw [if_neg haU]
    by_cases haD : A = D
    · subst A
      simp [hD]
    rw [if_neg haD]
    have n8 : A.card ≠ 8 := fun h => haU (eq_of_subset_of_card_le (hsub _ hA) (by omega))
    rcases (show A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨
      A.card = 6 ∨ A.card = 7 by omega) with h|h|h|h|h|h
    · simp [h]
    · rw [inter_eq_left.mpr (hDall _ hA (Or.inl h))]
      simp [h]
    · rw [inter_eq_left.mpr (hDall _ hA (Or.inr (Or.inl h)))]
      simp [h]
    · simp [h]; omega
    · rw [inter_eq_left.mpr (hDall _ hA (Or.inr (Or.inr h)))]
      simp [h]
    · simp [h]; omega
  have fU : F.filter (fun A => A = U) = {U} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact htop
  have fD : F.filter (fun A => A = D) = {D} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact hDF
  have hsum := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib] at hsum
  simp only [← sum_filter,fU,fD,sum_const,nsmul_eq_mul,card_singleton,Int.ofNat_one,one_mul] at hsum
  change (56 : ℤ)+15+(Z.card : ℤ)*(-7)+(T.card : ℤ)*(-7)+(S.card : ℤ)*29+
    (E.card : ℤ)*34 ≤ ∑ A ∈ F, w A at hsum
  have zT : (T.card : ℤ) ≤ 35 := by exact_mod_cast hTc
  have zS : (4 : ℤ) ≤ S.card := by exact_mod_cast hS
  have zE : (2 : ℤ) ≤ E.card := by exact_mod_cast hE
  have zZ : (Z.card : ℤ) ≤ 1 := by exact_mod_cast hZ
  have pos : (0 : ℤ) ≤ ∑ A ∈ F, w A := by omega
  have link : (∑ x ∈ D, score F x) = ∑ A ∈ F, w A := by simp only [w,score,sum_comm (s := D)]
  by_contra! h
  have neg (x : V) (_ : x ∈ D) : score F x ≤ -1 := by
    have bad : ¬ 0 ≤ score F x := fun hg => (not_le_of_gt (h x)) ((score_nonneg_iff F x).mp hg)
    omega
  have hh := sum_le_sum neg
  rw [link,sum_const,nsmul_eq_mul,hD] at hh
  omega

/-- When every sextic omits the same point, the coverage lemmas transfer
the relevant lower ranks to the seven-point support. -/
theorem cardinalityWeighted_eight_sextic_star
    (F : Finset (Finset V)) (U : Finset V) (x : V) (hx : x ∈ U)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hS : 4 ≤ (F.filter (fun A => A.card = 6)).card)
    (hE : 2 ≤ (F.filter (fun A => A.card = 7)).card)
    (hT : max 13 (6+2*(F.filter (fun A => A.card = 6)).card) <
      (F.filter (fun A => A.card = 3)).card)
    (hstar : ∀ A ∈ F, A.card = 6 → x ∉ A) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let D := U.erase x
  have hd : D.card = 7 := by rw [card_erase_of_mem hx,hU]
  apply cardinalityWeighted_eight_seven_point_support F U D htop hU hd (erase_subset ..)
    hsub hu hmin hS hE
  have sc (A : Finset V) (ha : A ∈ F) (h6 : A.card = 6) : A ⊆ D :=
    fun y hy => mem_erase.mpr ⟨fun h => hstar _ ha h6 (h ▸ hy),hsub _ ha hy⟩
  intro A ha h
  rcases h with h3|h4|h6
  · obtain ⟨B,hB,hB6,hAB⟩ := eight_all_triples_covered_at_fourteen F U hU hsub hu
      (by omega) A ha h3
    exact hAB.trans (sc _ hB hB6)
  · by_contra hbad
    have cap := eight_uncovered_quartic_triple_cap F U A hU hsub hu ha h4
      (fun B hB h6 hh => hbad (hh.trans (sc _ hB h6)))
    omega
  · exact sc _ ha h6

#print axioms cardinalityWeighted_eight_seven_point_support
#print axioms cardinalityWeighted_eight_sextic_star
end UnionClosedBoundary
