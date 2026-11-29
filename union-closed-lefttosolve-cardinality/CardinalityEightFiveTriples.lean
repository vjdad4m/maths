import CardinalityEightFiveTriplesGeometry
import CardinalityEightFourTriplesGeometry
import CardinalityEightFiveTriplesResidual
import CardinalityEightSevenSetCredit

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem eight_concentrated_four_sets_five_triples
    (F : Finset (Finset V)) (U C : Finset V)
    (htop : U ∈ F) (hU : U.card = 8) (hsub : ∀ A ∈ F, A ⊆ U)
    (hcF : C ∈ F) (hc : C.card = 5)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hT : (F.filter (fun A => A.card = 3)).card ≤ 5)
    (hD : 4 ≤ (F.filter (fun A => A.card = 4)).card)
    (hC : ∀ A ∈ F, A.card = 4 → A ⊆ C)
    (hr : ∀ A ∈ F, 5 ≤ A.card → A = C ∨ A = U) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let D := F.filter (fun A => A.card = 4)
  have choiceK : ∃ k ∈ C, D.card = 4 → ∀ A ∈ D, k ∈ A := by
    by_cases h4 : D.card = 4
    · let Z := D.biUnion (fun A => C \ A)
      have hz : Z.card ≤ 4 := by
        have hb : Z.card ≤ ∑ A ∈ D, (C \ A).card := card_biUnion_le
        have hh (A : Finset V) (ha : A ∈ D) : (C \ A).card = 1 := by
          obtain ⟨hF,j⟩ := mem_filter.mp ha
          rw [card_sdiff_of_subset (hC A hF j),hc,j]
        rw [sum_congr rfl hh] at hb
        simpa [h4] using hb
      have hn : (C \ Z).Nonempty := by
        apply card_pos.mp
        have hh := card_sdiff_add_card_inter C Z
        have hl := card_le_card (inter_subset_right (s₁ := C) (s₂ := Z))
        omega
      obtain ⟨k,hk⟩ := hn
      obtain ⟨hkc,hkz⟩ := mem_sdiff.mp hk
      refine ⟨k,hkc,fun _ A hA => ?_⟩
      by_contra h
      exact hkz (mem_biUnion.mpr ⟨A,hA,mem_sdiff.mpr ⟨hkc,h⟩⟩)
    · obtain ⟨k,hk⟩ := card_pos.mp (show 0 < C.card by omega)
      exact ⟨k,hk,fun hh => (h4 hh).elim⟩
  obtain ⟨k,hk,hall⟩ := choiceK
  let Z := F.filter (fun A => A.card = 0)
  let T := F.filter (fun A => A.card = 3)
  let N := F.filter (fun A => A.card = 4 ∧ k ∉ A)
  let lo (A : Finset V) : ℤ :=
    (if A = U then 8 else 0) + (if A = C then 5 else 0) +
      (if A.card = 0 then -1 else 0) + (if A.card = 3 then -4 else 0) +
      (if A.card = 4 then 4 else 0) + (if A.card = 4 ∧ k ∉ A then -9 else 0)
  have ez (A : Finset V) (hA : A ∈ Z) : A = ∅ := card_eq_zero.mp (mem_filter.mp hA).2
  have hz : Z.card ≤ 1 := card_le_one.mpr (fun A ha B hb => (ez A ha).trans (ez B hb).symm)
  have en (A : Finset V) (hA : A ∈ N) : A = C.erase k := by
    obtain ⟨hF,h4,hn⟩ := mem_filter.mp hA
    apply eq_of_subset_of_card_le
    · intro x hx
      exact mem_erase.mpr ⟨fun e => hn (e ▸ hx), hC A hF h4 hx⟩
    · rw [h4,card_erase_of_mem hk,hc]
  have hn : N.card ≤ 1 := card_le_one.mpr (fun A ha B hb => (en A ha).trans (en B hb).symm)
  have each (A : Finset V) (hA : A ∈ F) : lo A ≤ contribution k A := by
    have hrank : A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ 5 ≤ A.card := by
      by_cases hn : A.Nonempty
      · have := hshort A hA hn
        omega
      · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn))
    have one (h : A.card < 5) : A ≠ U ∧ A ≠ C :=
      ⟨fun e => by rw [e,hU] at h; omega,fun e => by rw [e,hc] at h; omega⟩
    have diff : C ≠ U := fun e => by rw [e,hU] at hc; omega
    dsimp [lo,contribution]
    rcases hrank with j|j|j|j
    · simp [j,(one (by omega)).1,(one (by omega)).2]
      omega
    · simp [j,(one (by omega)).1,(one (by omega)).2]
      omega
    · by_cases hh : k ∈ A <;> norm_num [j,hh,(one (by omega)).1,(one (by omega)).2]
    · rcases hr A hA j with rfl|rfl
      · simp [hc,diff,hk]
      · simp [hU,diff.symm,hsub C hcF hk]
  have sing (X : Finset V) (hx : X ∈ F) : F.filter (fun A => A = X) = {X} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact hx
  have hsum : 0 ≤ ∑ A ∈ F, lo A := by
    dsimp only [lo]
    simp only [sum_add_distrib,← sum_filter,sing U htop,sing C hcF,sum_const,nsmul_eq_mul]
    change 0 ≤ (1 : ℤ)*8 + (1 : ℤ)*5 + (Z.card : ℤ)*(-1) +
      (T.card : ℤ)*(-4) + (D.card : ℤ)*4 + (N.card : ℤ)*(-9)
    have ht : (T.card : ℤ) ≤ 5 := by exact_mod_cast hT
    have hzi : (Z.card : ℤ) ≤ 1 := by exact_mod_cast hz
    have hni : (N.card : ℤ) ≤ 1 := by exact_mod_cast hn
    have hd : 4 ≤ D.card := hD
    by_cases hh : D.card = 4
    · have hN : N = ∅ := eq_empty_iff_forall_notMem.mpr (fun A ha => by
        obtain ⟨hf,h4,hnk⟩ := mem_filter.mp ha
        exact hnk (hall hh A (mem_filter.mpr ⟨hf,h4⟩)))
      rw [hh,hN]
      norm_num
      omega
    · have h5 : (5 : ℤ) ≤ D.card := by exact_mod_cast (show 5 ≤ D.card by omega)
      omega
  exact ⟨k,(score_nonneg_iff F k).mp (hsum.trans (sum_le_sum each))⟩

/-- Cardinality-weighted union-closed inequality on an eight-element support
with no singleton or pair and at most five triples. -/
theorem cardinalityWeighted_eight_at_most_five_triples
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hT : (F.filter (fun A => A.card = 3)).card ≤ 5) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  by_cases h7 : ∃ A ∈ F, A.card = 7
  · exact cardinalityWeighted_eight_six_triples_with_seven F U htop hU hsub hu hshort (by omega) h7
  have hn7 : ∀ A ∈ F, A.card ≠ 7 := fun A hA he => h7 ⟨A,hA,he⟩
  by_contra hfail
  let D := F.filter (fun A => A.card = 4)
  let R := F.filter (fun A => A.card = 5)
  let S := F.filter (fun A => A.card = 6)
  have hD (A : Finset V) (hA : A ∈ D) : A.card = 4 := (mem_filter.mp hA).2
  have hR (A : Finset V) (hA : A ∈ R) : A.card = 5 := (mem_filter.mp hA).2
  have hun (A : Finset V) (hA : A ∈ D) (B : Finset V) (hB : B ∈ D) (hne : A ≠ B) :
      A ∪ B = U ∨ A ∪ B ∈ R ∨ A ∪ B ∈ S := by
    have hf := hu A (mem_filter.mp hA).1 B (mem_filter.mp hB).1
    have hs := hsub _ hf
    have hle := card_le_card hs
    have hx := hn7 _ hf
    have hp : 5 ≤ (A ∪ B).card := by
      by_contra h
      have aa : A = A ∪ B := eq_of_subset_of_card_le subset_union_left (by have := hD A hA; omega)
      have bb : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (by have := hD B hB; omega)
      exact hne (aa.trans bb.symm)
    rcases (show (A ∪ B).card = 5 ∨ (A ∪ B).card = 6 ∨ (A ∪ B).card = 8 by omega) with j|j|j
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨hf,j⟩))
    · exact Or.inr (Or.inr (mem_filter.mpr ⟨hf,j⟩))
    · exact Or.inl (eq_of_subset_of_card_le hs (by omega))
  have unionClass (A : Finset V) (hA : A ∈ F) (B : Finset V) (hB : B ∈ F)
      (hlarge : 6 ≤ (A ∪ B).card) : A ∪ B = U ∨ A ∪ B ∈ S := by
    have hf := hu A hA B hB
    have hs := hsub _ hf
    have hle := card_le_card hs
    have hn := hn7 _ hf
    by_cases he : (A ∪ B).card = 6
    · exact Or.inr (mem_filter.mpr ⟨hf,he⟩)
    · exact Or.inl (eq_of_subset_of_card_le hs (by omega))
  have res := cardinalityWeighted_eight_five_triples_remaining F U htop hU hsub hu hshort hT hn7 hfail
  change (S.card = 0 ∧ 4 ≤ D.card ∧ (D.card ≤ 5 → R.card = 1)) ∨
    (S.card = 1 ∧ 8 ≤ D.card ∧ R.card ≤ 3) ∨ (S.card = 2 ∧ 14 ≤ D.card ∧ R.card ≤ 1) at res
  rcases res with ⟨s0,q4,forceR⟩ | ⟨s1,q8,r3⟩ | ⟨s2,q14,r1⟩
  · have sb : ∀ A, A ∉ S := by simp [card_eq_zero.mp s0]
    have hr : R.card ≤ 2 := fiveFamily_full_pairs R U hU
      (fun A hA => ⟨hsub A (mem_filter.mp hA).1,hR A hA⟩) (by
        intro A hA B hB hn
        have hmin : 6 ≤ (A ∪ B).card := by
          by_contra h
          have ha' : A = A ∪ B := eq_of_subset_of_card_le subset_union_left (by have := hR A hA; omega)
          have hb' : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (by have := hR B hB; omega)
          exact hn (ha'.trans hb'.symm)
        exact (unionClass A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hmin).resolve_right (sb _))
    obtain ⟨C,hCR,hall⟩ := fourFamily_no_six_two_fives D R U hU (by omega) hr hD hR
      (fun A hA B hB hne => (hun A hA B hB hne).imp_right (fun h => h.resolve_right (sb _)))
    have hc := hR C hCR
    have le5 : D.card ≤ 5 := by
      calc
        D.card ≤ (C.powersetCard 4).card :=
          card_le_card (fun A hA => mem_powersetCard.mpr ⟨hall A hA,hD A hA⟩)
        _ = 5 := by rw [card_powersetCard,hc]; decide
    have r1 := forceR le5
    have hCx : ∀ A ∈ F, 5 ≤ A.card → A = C ∨ A = U := by
      intro A hA he
      have hle := card_le_card (hsub A hA)
      have hn := hn7 A hA
      rcases (show A.card = 5 ∨ A.card = 6 ∨ A.card = 8 by omega) with j|j|j
      · exact Or.inl (card_le_one.mp (by omega : R.card ≤ 1) _ (mem_filter.mpr ⟨hA,j⟩) _ hCR)
      · exact (sb A (mem_filter.mpr ⟨hA,j⟩)).elim
      · exact Or.inr (eq_of_subset_of_card_le (hsub A hA) (by omega))
    exact hfail (eight_concentrated_four_sets_five_triples F U C htop hU hsub
      (mem_filter.mp hCR).1 hc hshort hT q4 (fun A hA he => hall A (mem_filter.mpr ⟨hA,he⟩)) hCx)
  · obtain ⟨C,hSC⟩ := card_eq_one.mp s1
    have hc : C.card = 6 := (mem_filter.mp (show C ∈ S by simp [hSC])).2
    have rr (A : Finset V) (hA : A ∈ R) (B : Finset V) (hB : B ∈ R) (hne : A ≠ B) :
        A ∪ B = U ∨ A ∪ B = C := by
      have hmin : 6 ≤ (A ∪ B).card := by
        by_contra h
        have ea : A = A ∪ B := eq_of_subset_of_card_le subset_union_left (by have := hR A hA; omega)
        have eb : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (by have := hR B hB; omega)
        exact hne (ea.trans eb.symm)
      have hu' := unionClass A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hmin
      simpa [hSC] using hu'
    have q7 := fourFamily_one_six_three_fives D R U C hU hc r3 hD hR rr (by
      intro A hA X hX hne
      simpa [hSC] using hun A hA X hX hne)
    omega
  · obtain ⟨C,hC⟩ := card_pos.mp (show 0 < S.card by omega)
    have sj : (S.erase C).card = 1 := by rw [card_erase_of_mem hC,s2]
    obtain ⟨E,hE⟩ := card_pos.mp (show 0 < (S.erase C).card by omega)
    have hne := (mem_erase.mp hE).1
    have hES := (mem_erase.mp hE).2
    have hSCE : ∀ A ∈ S, A = C ∨ A = E := by
      intro A hA
      by_cases he : A = C
      · exact Or.inl he
      · exact Or.inr (card_le_one.mp (show (S.erase C).card ≤ 1 by omega)
          _ (mem_erase.mpr ⟨he,hA⟩) _ hE)
    have cc := (mem_filter.mp hC).2
    have ce := (mem_filter.mp hES).2
    have hmin : 7 ≤ (C ∪ E).card := by
      by_contra hn
      have eC : C = C ∪ E := eq_of_subset_of_card_le subset_union_left (by omega)
      have eE : E = C ∪ E := eq_of_subset_of_card_le subset_union_right (by omega)
      exact hne (eE.trans eC.symm)
    have hCE := (unionClass C (mem_filter.mp hC).1 E (mem_filter.mp hES).1 (by omega)).resolve_right
      (fun hh => by have := (mem_filter.mp hh).2; omega)
    have q7 := fourFamily_two_sixes_one_five D R U C E hU cc ce hCE r1 hD hR (by
      intro A hA X hX hne
      exact (hun A hA X hX hne).imp_right (fun hh => hh.imp_right (hSCE _)))
    omega

#print axioms cardinalityWeighted_eight_at_most_five_triples

end UnionClosedBoundary
