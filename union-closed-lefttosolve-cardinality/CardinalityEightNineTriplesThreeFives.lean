import CardinalityMixedCharge
import Mathlib.Tactic.Linarith

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

set_option maxHeartbeats 600000 in
/-- Reserve the scores of two six-sets and a seven-set, and retain the
minimum residual credit from three five-sets. Quartics
can belong to both six-sets only inside their at-most-five-element intersection. -/
theorem cardinalityWeighted_eight_nine_triples_with_two_sixes_one_seven_three_fives
    (F : Finset (Finset V)) (U B E C : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hbF : B ∈ F) (hb : B.card = 6)
    (heF : E ∈ F) (he6 : E.card = 6) (hBE : B ≠ E)
    (hcF : C ∈ F) (hc : C.card = 7)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hT : (F.filter (fun A => A.card = 3)).card ≤ 9)
    (hFives : 3 ≤ (F.filter (fun A => A.card = 5)).card) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let D := F.filter (fun A => A.card = 4)
  let T := F.filter (fun A => A.card = 3)
  let Z := F.filter (fun A => A.card = 0)
  let P := properPairs D U
  let cnt (A : Finset V) := (P.filter (fun p => p.1 ∪ p.2 = A)).card
  let w (A : Finset V) : ℤ := ∑ k ∈ U, contribution k A
  let bonus6 : ℤ := 198 - 2*(cnt B : ℤ)
  let bonusE : ℤ := 198 - 2*(cnt E : ℤ)
  let bonus7 : ℤ := 369 - 2*(cnt C : ℤ)
  let lo (A : Finset V) : ℤ :=
    9*(if A = U then 64 else 0) + (if A.card = 0 then -72 else 0) +
    (if A.card = 3 then -99 else 0) + (if A.card = 4 then -36 else 0) +
    (if A.card = 5 then 23 else 0) + 2 * (cnt A : ℤ) + (if A = B then bonus6 else 0) + (if A = E then bonusE else 0) +
    (if A = C then bonus7 else 0)
  have dprops (A : Finset V) (hA : A ∈ D) : A ⊆ U ∧ A.card = 4 :=
    ⟨hsub A (mem_filter.mp hA).1, (mem_filter.mp hA).2⟩
  let Inside (A : Finset V) := D.filter (fun X => X ⊆ A)
  have hqcap (A : Finset V) : cnt A ≤ (Inside A).card * (4 : ℕ).choose (8-A.card) := by
    calc
      cnt A ≤ ((mixedPairs (Inside A) (Inside A)).filter (fun p => p.1 ∪ p.2 = A)).card := by
        apply card_le_card
        intro p hp
        obtain ⟨hh,he⟩ := mem_filter.mp hp
        obtain ⟨hm,hne,_⟩ := mem_filter.mp hh
        obtain ⟨h1,h2⟩ := mem_product.mp hm
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_filter.mpr ⟨h1,he ▸ subset_union_left⟩,
           mem_filter.mpr ⟨h2,he ▸ subset_union_right⟩⟩,?_⟩,he⟩
        exact fun h => hne (eq_of_subset_of_card_le h (by rw [(dprops _ h2).2,(dprops _ h1).2]))
      _ ≤ _ := mixedPairs_fiber_le _ _ A 4 4
        (fun X hX => (dprops _ (mem_filter.mp hX).1).2)
        (fun X hX => (dprops _ (mem_filter.mp hX).1).2)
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
    have hcap := properPairs_fiber_le D U A 4 (fun X hX => (dprops X hX).2)
    change cnt A ≤ _ at hcap

    by_cases hAB : A = B
    · subst A
      have neBU : B ≠ U := fun e => by rw [e,hU] at hb; omega
      have neBC : B ≠ C := fun e => by rw [e,hc] at hb; omega
      dsimp only [lo,w]
      rw [sum_contribution U B (hsub B hA),hU]
      norm_num [bonus6,hb,neBU,neBC,hBE]
    by_cases hAE : A = E
    · subst A
      have neEU : E ≠ U := fun e => by rw [e,hU] at he6; omega
      have neEC : E ≠ C := fun e => by rw [e,hc] at he6; omega
      dsimp only [lo,w]
      rw [sum_contribution U E (hsub E hA),hU]
      norm_num [bonusE,he6,neEU,neEC,hAB]
    by_cases hAC : A = C
    · subst A
      have neCU : C ≠ U := fun e => by rw [e,hU] at hc; omega
      dsimp only [lo,w]
      rw [sum_contribution U C (hsub C hA),hU]
      norm_num [bonus7,hc,neCU,hAB,hAE]
    dsimp only [lo,w]
    rw [sum_contribution U A (hsub A hA),hU]
    simp only [he,hAB,hAE,hAC,if_false,add_zero]
    rcases (show A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨
      A.card = 6 ∨ A.card = 7 ∨ A.card = 8 by omega) with j|j|j|j|j|j|j
    all_goals first
      | have e : A.card < 5 ∨ A = U := by
          by_cases h : A.card < 5
          · exact Or.inl h
          · exact Or.inr (he.mpr (by omega))
        rw [zeroCnt A e,j]
        norm_num
      | rw [j] at hcap ⊢
        norm_num [Nat.choose] at hcap ⊢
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
  have sing (X : Finset V) (hX : X ∈ F) : F.filter (fun A => A = X) = {X} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact hX
  have cnt6 := hqcap B
  have cntE := hqcap E
  have cnt7 := hqcap C
  rw [hb] at cnt6
  rw [he6] at cntE
  rw [hc] at cnt7
  norm_num [Nat.choose] at cnt6 cntE cnt7
  have hC := card_filter_le D (fun X => X ⊆ C)
  change (Inside C).card ≤ D.card at hC
  have hcap : (Inside B).card + (Inside E).card ≤ D.card + 5 := by
    have hh := card_union_add_card_inter (Inside B) (Inside E)
    have hcD : (Inside B ∪ Inside E).card ≤ D.card := card_le_card
      (union_subset (filter_subset _ _) (filter_subset _ _))
    have hBe : (B ∩ E).card ≤ 5 := by
      have hj := card_union_add_card_inter B E
      have hl : 6 < (B ∪ E).card := by
        by_contra h
        have ex : B = B ∪ E := eq_of_subset_of_card_le subset_union_left (by omega)
        have ey : E = B ∪ E := eq_of_subset_of_card_le subset_union_right (by omega)
        exact hBE (ex.trans ey.symm)
      omega
    have hc5 : (Inside B ∩ Inside E).card ≤ 5 := by
      calc
        _ ≤ ((B ∩ E).powersetCard 4).card := card_le_card (fun X hX => by
          obtain ⟨hxB,hxE⟩ := mem_inter.mp hX
          exact mem_powersetCard.mpr ⟨subset_inter (mem_filter.mp hxB).2
            (mem_filter.mp hxE).2,(dprops X (mem_filter.mp hxB).1).2⟩)
        _ = (B ∩ E).card.choose 4 := card_powersetCard _ _
        _ ≤ (5 : ℕ).choose 4 := Nat.choose_le_choose 4 hBe
        _ = 5 := by decide
    omega
  have c6i : (cnt B : ℤ) + (cnt E : ℤ) ≤ 6*(D.card : ℤ) + 30 := by
    have hh : cnt B + cnt E ≤ 6*D.card + 30 := by omega
    exact_mod_cast hh
  have c7i : (cnt C : ℤ) ≤ 4*(D.card : ℤ) := by
    have hh : cnt C ≤ 4*D.card := by omega
    exact_mod_cast hh
  have hsumlo : -72 < ∑ A ∈ F, lo A := by
    dsimp only [lo]
    simp only [sum_add_distrib,← mul_sum,← sum_filter,one,sing B hbF,sing E heF,sing C hcF,sum_const,nsmul_eq_mul,← hp]
    change -72 < 9 * 64 + (Z.card : ℤ) * (-72) + (T.card : ℤ) * (-99) +
      (D.card : ℤ) * (-36) + ((F.filter (fun A => A.card = 5)).card : ℤ)*23 +
      2 * P.card + (1 : ℤ)*bonus6 +
      (1 : ℤ)*bonusE + (1 : ℤ)*bonus7
    have ht : (T.card : ℤ) ≤ 9 := by exact_mod_cast hT
    have hFi : (3 : ℤ) ≤ ((F.filter (fun A => A.card = 5)).card : ℤ) := by exact_mod_cast hFives
    have hzi : (Z.card : ℤ) ≤ 1 := by exact_mod_cast hz
    dsimp only [bonus6,bonusE,bonus7]
    nlinarith only [hqi,ht,hzi,hFi,c6i,c7i,sq_nonneg ((D.card : ℤ)-15)]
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

#print axioms cardinalityWeighted_eight_nine_triples_with_two_sixes_one_seven_three_fives
end UnionClosedBoundary
