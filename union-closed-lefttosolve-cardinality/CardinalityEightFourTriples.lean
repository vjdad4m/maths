import CardinalityEightFourTriplesGeometry

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem eight_concentrated_four_sets
    (F : Finset (Finset V)) (U C : Finset V)
    (htop : U ∈ F) (hU : U.card = 8) (hsub : ∀ A ∈ F, A ⊆ U)
    (hcF : C ∈ F) (hc : C.card = 5)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hT : (F.filter (fun A => A.card = 3)).card ≤ 4)
    (hD : (F.filter (fun A => A.card = 4)).card = 5)
    (hC : ∀ A ∈ F, A.card = 4 → A ⊆ C)
    (hr : ∀ A ∈ F, 5 ≤ A.card → A = C ∨ A = U) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < C.card by omega)
  let Z := F.filter (fun A => A.card = 0)
  let T := F.filter (fun A => A.card = 3)
  let D := F.filter (fun A => A.card = 4)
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
    have ht : (T.card : ℤ) ≤ 4 := by exact_mod_cast hT
    have hzi : (Z.card : ℤ) ≤ 1 := by exact_mod_cast hz
    have hni : (N.card : ℤ) ≤ 1 := by exact_mod_cast hn
    have hd : D.card = 5 := hD
    rw [hd]
    norm_num
    linarith
  exact ⟨k,(score_nonneg_iff F k).mp (hsum.trans (sum_le_sum each))⟩

/-- Cardinality-weighted union-closed inequality on an eight-element support
with no singleton or pair and at most four triples. -/
theorem cardinalityWeighted_eight_at_most_four_triples
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hT : (F.filter (fun A => A.card = 3)).card ≤ 4) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  by_cases h7 : ∃ A ∈ F, A.card = 7
  · exact cardinalityWeighted_eight_four_triples_with_seven F U htop hU hsub hu hshort hT h7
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
  have res := cardinalityWeighted_eight_four_triples_remaining F U htop hU hsub hu hshort hT hn7 hfail
  change (S.card = 0 ∧ ((D.card = 5 ∧ R.card = 1) ∨ (D.card = 7 ∧ R.card = 2))) ∨
    (S.card = 1 ∧ (((D.card = 9 ∨ D.card = 10) ∧ R.card = 0) ∨ (D.card = 11 ∧ R.card = 1))) at res
  rcases res with ⟨s0,r⟩ | ⟨s1,r⟩
  · have sb : ∀ A, A ∉ S := by simp [card_eq_zero.mp s0]
    have hq : 3 ≤ D.card := by rcases r with ⟨e,_⟩ | ⟨e,_⟩ <;> omega
    have hr : R.card ≤ 2 := by rcases r with ⟨_,e⟩ | ⟨_,e⟩ <;> omega
    obtain ⟨C,hCR,hall⟩ := fourFamily_no_six_two_fives D R U hU hq hr hD hR
      (fun A hA B hB hne => (hun A hA B hB hne).imp_right (fun h => h.resolve_right (sb _)))
    have hc := hR C hCR
    have le5 : D.card ≤ 5 := by
      calc
        D.card ≤ (C.powersetCard 4).card :=
          card_le_card (fun A hA => mem_powersetCard.mpr ⟨hall A hA,hD A hA⟩)
        _ = 5 := by rw [card_powersetCard,hc]; decide
    have q5r1 : D.card = 5 ∧ R.card = 1 := r.resolve_right (fun h => by omega)
    have hCx : ∀ A ∈ F, 5 ≤ A.card → A = C ∨ A = U := by
      intro A hA he
      have hle := card_le_card (hsub A hA)
      have hn := hn7 A hA
      rcases (show A.card = 5 ∨ A.card = 6 ∨ A.card = 8 by omega) with j|j|j
      · exact Or.inl (card_le_one.mp (by omega : R.card ≤ 1) _ (mem_filter.mpr ⟨hA,j⟩) _ hCR)
      · exact (sb A (mem_filter.mpr ⟨hA,j⟩)).elim
      · exact Or.inr (eq_of_subset_of_card_le (hsub A hA) (by omega))
    exact hfail (eight_concentrated_four_sets F U C htop hU hsub (mem_filter.mp hCR).1 hc hshort
      hT q5r1.1 (fun A hA he => hall A (mem_filter.mpr ⟨hA,he⟩)) hCx)
  · have r1 : R.card ≤ 1 := by rcases r with ⟨_,e⟩ | ⟨_,e⟩ <;> omega
    have q9 : 9 ≤ D.card := by
      rcases r with ⟨e,_⟩ | ⟨e,_⟩
      · rcases e with e|e <;> omega
      · omega
    obtain ⟨C,hSC⟩ := card_eq_one.mp s1
    have hc : C.card = 6 := (mem_filter.mp (show C ∈ S by simp [hSC])).2
    have ther : ∃ B : Finset V, B.card ≤ 5 ∧ ∀ X ∈ R, X = B := by
      by_cases hne : R.Nonempty
      · obtain ⟨B,hB⟩ := hne
        exact ⟨B, by rw [hR B hB],fun X hX => card_le_one.mp r1 _ hX _ hB⟩
      · exact ⟨∅,by simp,fun X hX => (hne ⟨X,hX⟩).elim⟩
    obtain ⟨B,hB,hRB⟩ := ther
    have q8 := fourFamily_one_six_one_five D U B C hU hB hc hD (by
      intro A hA X hX hne
      rcases hun A hA X hX hne with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl (hRB _ h))
      · exact Or.inr (Or.inr (by simpa [hSC] using h)))
    omega

#print axioms cardinalityWeighted_eight_at_most_four_triples

end UnionClosedBoundary
