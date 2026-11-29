import CardinalityMixedCharge
import Mathlib.Tactic.Linarith

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Each seven-set provides an additional rank-dependent credit. Chosen
coordinate scores are integral, so eight negative scores would total ≤ -8. -/
theorem cardinalityWeighted_eight_seven_set_credit
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hbudget : 99 * ((F.filter (fun A => A.card = 3)).card : ℤ) ≤
      375 + 289 * ((F.filter (fun A => A.card = 7)).card : ℤ) -
      8 * ((F.filter (fun A => A.card = 7)).card : ℤ)^2) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let D := F.filter (fun A => A.card = 4)
  let T := F.filter (fun A => A.card = 3)
  let Z := F.filter (fun A => A.card = 0)
  let P := properPairs D U
  let cnt (A : Finset V) := (P.filter (fun p => p.1 ∪ p.2 = A)).card
  let w (A : Finset V) : ℤ := ∑ k ∈ U, contribution k A
  let E := F.filter (fun A => A.card = 7)
  let bonus : ℤ := 369 - 8*(D.card : ℤ)
  let lo (A : Finset V) : ℤ :=
    9*(if A = U then 64 else 0) + (if A.card = 0 then -72 else 0) +
    (if A.card = 3 then -99 else 0) + (if A.card = 4 then -36 else 0) +
    2 * (cnt A : ℤ) + (if A.card = 7 then bonus else 0)
  have dprops (A : Finset V) (hA : A ∈ D) : A ⊆ U ∧ A.card = 4 :=
    ⟨hsub A (mem_filter.mp hA).1, (mem_filter.mp hA).2⟩
  have hqcap (A : Finset V) : cnt A ≤ D.card * (4 : ℕ).choose (8-A.card) := by
    calc
      cnt A ≤ ((mixedPairs D D).filter (fun p => p.1 ∪ p.2 = A)).card := by
        apply card_le_card
        intro p hp
        obtain ⟨hh,he⟩ := mem_filter.mp hp
        obtain ⟨hm,hne,_⟩ := mem_filter.mp hh
        obtain ⟨h1,h2⟩ := mem_product.mp hm
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hm,
          fun h => hne (eq_of_subset_of_card_le h (by rw [(dprops _ h2).2,(dprops _ h1).2]))⟩,he⟩
      _ ≤ _ := mixedPairs_fiber_le D D A 4 4
        (fun B hB => (dprops _ hB).2) (fun B hB => (dprops _ hB).2)
  have pprops (p : Finset V × Finset V) (hp : p ∈ P) :
      p.1 ∪ p.2 ∈ F ∧ 5 ≤ (p.1 ∪ p.2).card ∧ p.1 ∪ p.2 ≠ U := by
    obtain ⟨hm,hne,hneq⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    refine ⟨hu _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1, ?_, hneq⟩
    have hcA := (dprops _ ha).2
    have hcB := (dprops _ hb).2
    by_contra h
    have aa : p.1 = p.1 ∪ p.2 := eq_of_subset_of_card_le subset_union_left (by omega)
    have bb : p.2 = p.1 ∪ p.2 := eq_of_subset_of_card_le subset_union_right (by omega)
    exact hne (aa.trans bb.symm)
  have zeroCnt (A : Finset V) (hA : A.card < 5 ∨ A = U) : cnt A = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp,hE⟩ := mem_filter.mp hp
    obtain ⟨_,hL,hneq⟩ := pprops p hp
    rw [hE] at hL hneq
    rcases hA with hA | hA
    · omega
    · exact hneq hA
  have each (A : Finset V) (hA : A ∈ F) : lo A ≤ 9*w A := by
    have hC := card_le_card (hsub A hA)
    rw [hU] at hC
    have hh : A.card = 0 ∨ 3 ≤ A.card := by
      by_cases hn : A.Nonempty
      · exact Or.inr (hshort A hA hn)
      · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn))
    have he : A = U ↔ A.card = 8 := by
      constructor
      · rintro rfl
        exact hU
      · intro h8
        exact eq_of_subset_of_card_le (hsub A hA) (by omega)
    dsimp only [lo,w]
    rw [sum_contribution U A (hsub A hA),hU]
    simp only [he]
    have hcap := properPairs_fiber_le D U A 4 (fun X hX => (dprops X hX).2)
    change cnt A ≤ _ at hcap
    have hc := hqcap A
    rcases (show A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨
      A.card = 6 ∨ A.card = 7 ∨ A.card = 8 by omega) with j|j|j|j|j|j|j
    all_goals first
      | have e : A.card < 5 ∨ A = U := by
          by_cases h : A.card < 5
          · exact Or.inl h
          · exact Or.inr (he.mpr (by omega))
        rw [zeroCnt A e,j]
        norm_num
      | rw [j] at hcap hc ⊢
        norm_num [Nat.choose] at hcap hc ⊢
        try dsimp only [bonus]
        omega
  have hz : Z.card ≤ 1 := by
    calc
      _ ≤ ({∅} : Finset (Finset V)).card :=
        card_le_card (fun A hA => mem_singleton.mpr (card_eq_zero.mp (mem_filter.mp hA).2))
      _ = 1 := card_singleton _
  have hq := properPairs_lower D U 4 hU dprops
  change D.card * D.card ≤ P.card + 2*D.card at hq
  have hqi : (D.card : ℤ) * D.card ≤ (P.card : ℤ) + 2*D.card := by exact_mod_cast hq
  have hp : (P.card : ℤ) = ∑ A ∈ F, (cnt A : ℤ) := by
    exact_mod_cast (card_eq_sum_card_fiberwise (f := fun p : Finset V × Finset V => p.1 ∪ p.2)
      (s := P) (t := F) (fun p hp => (pprops p hp).1))
  have one : F.filter (fun A => A = U) = {U} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact htop
  have hsumlo : -72 < ∑ A ∈ F, lo A := by
    dsimp only [lo]
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib]
    simp only [← mul_sum,← sum_filter,one,sum_const,nsmul_eq_mul,← hp]
    change -72 < 9 * 64 + (Z.card : ℤ) * (-72) + (T.card : ℤ) * (-99) +
      (D.card : ℤ) * (-36) + 2 * P.card + (E.card : ℤ) * bonus
    have hb : 99*(T.card : ℤ) ≤ 375 + 289*(E.card : ℤ) - 8*(E.card : ℤ)^2 := hbudget
    have hzi : (Z.card : ℤ) ≤ 1 := by exact_mod_cast hz
    dsimp only [bonus]
    nlinarith [sq_nonneg ((D.card : ℤ) - 10 - 2*(E.card : ℤ))]
  have htotal : -8 < ∑ A ∈ F, w A := by
    have hh := hsumlo.trans_le (sum_le_sum each)
    rw [← mul_sum] at hh
    omega
  have hsum : -8 < ∑ k ∈ U, score F k := by
    simp only [score,sum_comm (s := U) (t := F)]
    exact htotal
  by_contra hn
  have hneg (k : V) (hk : k ∈ U) : score F k ≤ -1 := by
    have hh : score F k < 0 :=
      lt_of_not_ge (fun hh => hn ⟨k,(score_nonneg_iff F k).1 hh⟩)
    omega
  have hh := sum_le_sum hneg
  simp only [sum_const,nsmul_eq_mul,hU] at hh
  omega

theorem cardinalityWeighted_eight_six_triples_with_seven
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hT : (F.filter (fun A => A.card = 3)).card ≤ 6)
    (h7 : ∃ C ∈ F, (C : Finset V).card = 7) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  apply cardinalityWeighted_eight_seven_set_credit F U htop hU hsub hu hshort
  let E := F.filter (fun A => A.card = 7)
  have ht : ((F.filter (fun A => A.card = 3)).card : ℤ) ≤ 6 := by exact_mod_cast hT
  have he : 1 ≤ E.card := by
    obtain ⟨C,hCF,hC7⟩ := h7
    exact card_pos.mpr ⟨C,mem_filter.mpr ⟨hCF,hC7⟩⟩
  have he8 : E.card ≤ 8 := by
    calc
      E.card ≤ (U.powersetCard 7).card := card_le_card (fun A hA =>
        mem_powersetCard.mpr ⟨hsub A (mem_filter.mp hA).1,(mem_filter.mp hA).2⟩)
      _ = 8 := by rw [card_powersetCard,hU]; decide
  have he' : (1 : ℤ) ≤ E.card := by exact_mod_cast he
  have he8' : (E.card : ℤ) ≤ 8 := by exact_mod_cast he8
  change 99 * _ ≤ 375 + 289*(E.card : ℤ) - 8*(E.card : ℤ)^2
  nlinarith [mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr he8')]

#print axioms cardinalityWeighted_eight_seven_set_credit
#print axioms cardinalityWeighted_eight_six_triples_with_seven

end UnionClosedBoundary
