import CardinalityNineDirectCredit

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- If a complementary pair of a seven-set belongs to no proper member of
size above five, its proper containing sets have a common support of size
at most five. This leaves at most four triples and four quartics. -/
theorem cardinalityWeighted_nine_twin_low_support
    (F : Finset (Finset V)) (U D : Finset V)
    (htop : U ∈ F) (hU : U.card = 9) (hD : D ∈ F) (hd : D.card = 7)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hn8 : ∀ A ∈ F, A.card ≠ 8)
    (hc : ∀ A ∈ F, A ≠ U → U \ D ⊆ A → A.card ≤ 5) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let P := U \ D
  let R := F.filter (fun A => A ≠ U ∧ P ⊆ A)
  have hDU : D ⊆ U := hsub D hD
  have hp : P.card = 2 := by rw [card_sdiff_of_subset hDU,hU,hd]
  have pd (A : Finset V) (ha : A ∈ F) : A ⊆ D ∨ P ⊆ A := by
    by_cases h : A ⊆ D
    · exact Or.inl h
    right
    have c := card_le_card (union_subset (hsub _ ha) hDU)
    rw [hU] at c
    have hD7 : 7 < (A ∪ D).card := by
      by_contra! hh
      have hEq : D = A ∪ D := eq_of_subset_of_card_le subset_union_right (by omega)
      exact h (hEq ▸ subset_union_left)
    have hno := hn8 _ (hu _ ha _ hD)
    have fact : A ∪ D = U :=
      eq_of_subset_of_card_le (union_subset (hsub _ ha) hDU) (by omega)
    intro x hx
    exact (mem_union.mp (fact.symm ▸ (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2
  by_cases hR : R.Nonempty
  swap
  · let G := F.filter (fun A => A ⊆ D)
    have hDG : D ∈ G := mem_filter.mpr ⟨hD,Subset.rfl⟩
    have huG (A : Finset V) (ha : A ∈ G) (B : Finset V) (hb : B ∈ G) : A ∪ B ∈ G := by
      obtain ⟨hAF,hAD⟩ := mem_filter.mp ha
      obtain ⟨hBF,hBD⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨hu _ hAF _ hBF,union_subset hAD hBD⟩
    have gu : (G.biUnion id).card ≤ 7 := by
      have hs : G.biUnion id ⊆ D := by
        intro x hx
        obtain ⟨A,ha,hxA⟩ := mem_biUnion.mp hx
        exact (mem_filter.mp ha).2 hxA
      exact (card_le_card hs).trans_eq hd
    obtain ⟨k,hk⟩ := cardinalityWeighted_seven G
      ⟨D,hDG,card_pos.mp (by omega)⟩ huG gu
    have w : k ∈ D := by
      by_contra hn
      have h0 : G.filter (fun A => k ∈ A) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro A ha
        obtain ⟨ha,hm⟩ := mem_filter.mp ha
        exact hn ((mem_filter.mp ha).2 hm)
      have hm : D ∈ G.filter (fun A => k ∉ A) := mem_filter.mpr ⟨hDG,hn⟩
      have hh : D.card+1 ≤ ∑ A ∈ G.filter (fun A => k ∉ A), (A.card+1) :=
        single_le_sum (f := fun A => A.card+1) (fun _ _ => Nat.zero_le _) hm
      rw [h0,sum_empty] at hk
      omega
    have topNot : U ∉ G := by
      intro h
      have q := card_le_card ((mem_filter.mp h).2)
      omega
    have eqF : F = insert U G := by
      ext A
      rw [mem_insert]
      constructor
      · intro ha
        by_cases h : A = U
        · exact Or.inl h
        rcases pd A ha with d|p
        · exact Or.inr (mem_filter.mpr ⟨ha,d⟩)
        · exact False.elim (hR ⟨A,mem_filter.mpr ⟨ha,h,p⟩⟩)
      · rintro (rfl|h)
        · exact htop
        · exact (mem_filter.mp h).1
    refine ⟨k,(score_nonneg_iff F k).mp ?_⟩
    have hscore := (score_nonneg_iff G k).mpr hk
    rw [eqF]
    unfold score
    rw [sum_insert topNot]
    have hterm : contribution k U = U.card := by simp [contribution,hDU w]
    rw [hterm]
    change (0 : ℤ) ≤ (U.card : ℤ) + score G k
    omega
  have rclosed (A : Finset V) (ha : A ∈ R) (B : Finset V) (hb : B ∈ R) : A ∪ B ∈ R := by
    obtain ⟨haf,haU,haP⟩ := mem_filter.mp ha
    obtain ⟨hbf,hbU,hbP⟩ := mem_filter.mp hb
    have il := card_le_card (subset_inter haP hbP)
    have bal := card_union_add_card_inter A B
    have ha5 := hc A haf haU haP
    have hb5 := hc B hbf hbU hbP
    have hne : A ∪ B ≠ U := fun h => by rw [h] at bal; omega
    exact mem_filter.mpr ⟨hu _ haf _ hbf,hne,haP.trans subset_union_left⟩
  have unions (S : Finset (Finset V)) (hS : S ⊆ R) (hn : S.Nonempty) : S.biUnion id ∈ R := by
    induction S using Finset.induction_on with
    | empty => simp at hn
    | insert A S _ ih =>
      rw [biUnion_insert]
      by_cases h : S.Nonempty
      · exact rclosed A (hS (mem_insert_self ..)) _ (ih ((subset_insert ..).trans hS) h)
      · have eq := not_nonempty_iff_eq_empty.mp h
        simpa [eq] using hS (mem_insert_self A S)
  let B := R.biUnion id
  have hB : B ∈ R := unions R Subset.rfl hR
  obtain ⟨hBF,hBU,hBP⟩ := mem_filter.mp hB
  have hB5 := hc _ hBF hBU hBP
  let W := B \ P
  let Y := U \ B
  have w3 : W.card ≤ 3 := by
    rw [card_sdiff_of_subset hBP,hp]
    omega
  have y4 : 4 ≤ Y.card := by
    rw [card_sdiff_of_subset (hsub _ hBF),hU]
    omega
  have rsub (A : Finset V) (hA : A ∈ F) (hU : A ≠ U) (hP : P ⊆ A) : A ⊆ B :=
    subset_biUnion_of_mem id (mem_filter.mpr ⟨hA,hU,hP⟩)
  have avoiding (A : Finset V) (ha : A ∈ F) (hAD : A ⊆ D) :
      A ⊆ W ∨ Y ⊆ A := by
    have hF := hu _ ha _ hBF
    by_cases h : A ∪ B = U
    · right
      intro x hx
      exact (mem_union.mp (h.symm ▸ (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2
    left
    have hj := rsub _ hF h (hBP.trans subset_union_right)
    intro x hx
    exact mem_sdiff.mpr ⟨hj (mem_union_left _ hx),fun hp => (mem_sdiff.mp hp).2 (hAD hx)⟩
  let L (r : ℕ) := F.filter (fun A => A.card = r ∧ P ⊆ A)
  have low (r : ℕ) (rh : r < 9) : (L r).card ≤ W.card.choose (r-2) := by
    have c := card_le_card_of_injOn (fun A => A \ P) (s := L r) (t := W.powersetCard (r-2))
      (fun A ha => by
        obtain ⟨hAF,hAr,hAP⟩ := mem_filter.mp ha
        have nou : A ≠ U := fun h => by rw [h,hU] at hAr; omega
        exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left _ (rsub A hAF nou hAP),by
          rw [card_sdiff_of_subset hAP,hAr,hp]⟩)
      (fun A ha C hc he => by
        change A \ P = C \ P at he
        have hh := congrArg (fun Q => Q ∪ P) he
        rwa [sdiff_union_of_subset (mem_filter.mp ha).2.2,sdiff_union_of_subset (mem_filter.mp hc).2.2] at hh)
    rwa [card_powersetCard] at c
  have l3 : (L 3).card ≤ 3 := (low 3 (by decide)).trans (Nat.choose_le_choose _ w3)
  have l4 : (L 4).card ≤ 3 := (low 4 (by decide)).trans (Nat.choose_le_choose _ w3)
  have t : (F.filter (fun A => A.card = 3)).card ≤ 4 := by
    have cov : F.filter (fun A => A.card = 3) ⊆ L 3 ∪ {W} := by
      intro A ha
      obtain ⟨hA,h3⟩ := mem_filter.mp ha
      rcases pd A hA with hd|hp
      · rcases avoiding A hA hd with h|h
        · exact mem_union_right _ (mem_singleton.mpr (eq_of_subset_of_card_le h (by omega)))
        · have p := card_le_card h
          omega
      · exact mem_union_left _ (mem_filter.mpr ⟨hA,h3,hp⟩)
    have h := card_le_card cov
    have hh := card_union_le (L 3) ({W} : Finset (Finset V))
    rw [card_singleton] at hh
    omega
  have q : (F.filter (fun A => A.card = 4)).card ≤ 4 := by
    have cov : F.filter (fun A => A.card = 4) ⊆ L 4 ∪ {Y} := by
      intro A ha
      obtain ⟨hA,h4⟩ := mem_filter.mp ha
      rcases pd A hA with hd|hp
      · rcases avoiding A hA hd with h|h
        · have p := card_le_card h
          omega
        · exact mem_union_right _ (mem_singleton.mpr (eq_of_subset_of_card_le h (by omega)).symm)
      · exact mem_union_left _ (mem_filter.mpr ⟨hA,h4,hp⟩)
    have h := card_le_card cov
    have hh := card_union_le (L 4) ({Y} : Finset (Finset V))
    rw [card_singleton] at hh
    omega
  have e : 1 ≤ (F.filter (fun A => A.card = 7)).card := card_pos.mpr ⟨D,mem_filter.mpr ⟨hD,hd⟩⟩
  apply cardinalityWeighted_nine_direct_rank_credit F U htop hU hsub hmin
  omega

#print axioms cardinalityWeighted_nine_twin_low_support
end UnionClosedBoundary
