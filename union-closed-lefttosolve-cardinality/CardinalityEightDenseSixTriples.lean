import CardinalityEightDenseSixScore

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Outside a six-point core containing every quartic, there are at most
three triples at each single outside point and one triple using both. -/
theorem eight_dense_six_triple_caps_full (F : Finset (Finset V)) (U D : Finset V)
    (hU : U.card = 8) (hd : D.card = 6) (hDU : D ⊆ U)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hqin : ∀ A ∈ F, A.card = 4 → A ⊆ D) :
    (F.filter (fun A => A.card = 3)).card ≤ 27 ∧
    (F.filter (fun A => A.card = 3 ∧ ¬ A ⊆ D)).card ≤ 7 ∧
    (F.filter (fun A => A.card = 3 ∧ (A ∩ D).card = 1)).card ≤ 1 := by
  classical
  let T := F.filter (fun A => A.card = 3)
  let O := U \ D
  have hO : O.card = 2 := by rw [card_sdiff_of_subset hDU,hU,hd]
  obtain ⟨x,y,hxy,hOxy⟩ := card_eq_two.mp hO
  have hxo : x ∈ O := hOxy ▸ mem_insert_self _ _
  have hyo : y ∈ O := hOxy ▸ mem_insert_of_mem (mem_singleton_self _)
  let L (x : V) := T.filter (fun A => x ∈ A ∧ (A ∩ D).card = 2)
  let B := T.filter (fun A => O ⊆ A)
  let G := T.filter (fun A => A ⊆ D)
  have cardL (z : V) (hz : z ∈ O) : (L z).card ≤ 3 := by
    have hzD := (mem_sdiff.mp hz).2
    have pw : ((L z : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint (fun A => A ∩ D) := by
      intro A hA B' hB hne
      obtain ⟨hAT,hAz,_⟩ := mem_filter.mp hA
      obtain ⟨hBT,hBz,_⟩ := mem_filter.mp hB
      obtain ⟨hAF,hA3⟩ := mem_filter.mp hAT
      obtain ⟨hBF,hB3⟩ := mem_filter.mp hBT
      apply Finset.disjoint_left.mpr
      intro w hwA hwB
      have hzw : z ≠ w := fun h => hzD (h.symm ▸ (mem_inter.mp hwA).2)
      have j : 1 < (A ∩ B').card := one_lt_card.mpr
        ⟨z,mem_inter.mpr ⟨hAz,hBz⟩,w,mem_inter.mpr ⟨(mem_inter.mp hwA).1,(mem_inter.mp hwB).1⟩,hzw⟩
      have h4 : (A ∪ B').card = 4 := by
        have hc := card_union_add_card_inter A B'
        have hA' := card_le_card (subset_union_left : A ⊆ A ∪ B')
        by_contra hn
        have eqA : A = A ∪ B' := eq_of_subset_of_card_le subset_union_left (by omega)
        have eqB : B' = A ∪ B' := eq_of_subset_of_card_le subset_union_right (by omega)
        exact hne (eqA.trans eqB.symm)
      exact hzD (hqin _ (hu A hAF B' hBF) h4 (mem_union_left _ hAz))
    have uni : (L z).biUnion (fun A => A ∩ D) ⊆ D := fun a ha => by
      obtain ⟨A,_,h⟩ := mem_biUnion.mp ha
      exact (mem_inter.mp h).2
    have hc := card_le_card uni
    rw [card_biUnion pw,hd] at hc
    have hsum : (∑ A ∈ L z, (A ∩ D).card) = 2 * (L z).card := by
      rw [sum_const_nat (fun A ha => (mem_filter.mp ha).2.2),mul_comm]
    omega
  have cardB : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro A hA B' hB
    by_contra hne
    obtain ⟨hAT,hOA⟩ := mem_filter.mp hA
    obtain ⟨hBT,hOB⟩ := mem_filter.mp hB
    obtain ⟨hAF,hA3⟩ := mem_filter.mp hAT
    obtain ⟨hBF,hB3⟩ := mem_filter.mp hBT
    have j : 2 ≤ (A ∩ B').card := hO ▸ card_le_card (subset_inter hOA hOB)
    have h4 : (A ∪ B').card = 4 := by
      have hc := card_union_add_card_inter A B'
      have hA' := card_le_card (subset_union_left : A ⊆ A ∪ B')
      by_contra hn
      have eqA : A = A ∪ B' := eq_of_subset_of_card_le subset_union_left (by omega)
      have eqB : B' = A ∪ B' := eq_of_subset_of_card_le subset_union_right (by omega)
      exact hne (eqA.trans eqB.symm)
    exact (mem_sdiff.mp hxo).2 (hqin _ (hu A hAF B' hBF) h4 (mem_union_left _ (hOA hxo)))
  have cardG : G.card ≤ 20 := by
    have hs : G ⊆ D.powersetCard 3 := fun A ha =>
      mem_powersetCard.mpr ⟨(mem_filter.mp ha).2,(mem_filter.mp (mem_filter.mp ha).1).2⟩
    have h := card_le_card hs
    rw [card_powersetCard,hd] at h
    exact h
  have out : T.filter (fun A => ¬ A ⊆ D) ⊆ L x ∪ L y ∪ B := by
    intro A hA
    obtain ⟨hAT,hAD⟩ := mem_filter.mp hA
    obtain ⟨hAF,hA3⟩ := mem_filter.mp hAT
    have hAO : A \ D ⊆ O := fun z hz =>
      mem_sdiff.mpr ⟨hsub _ hAF (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩
    have hcard := card_le_card hAO
    rw [hO] at hcard
    have hp : (A \ D).Nonempty := by
      rw [sdiff_nonempty]
      exact hAD
    by_cases hb : (A \ D).card = 2
    · have eq : A \ D = O := eq_of_subset_of_card_le hAO (by omega)
      exact mem_union_right _ (mem_filter.mpr ⟨hAT,eq ▸ sdiff_subset⟩)
    have hz : (A \ D).card = 1 := by have := card_pos.mpr hp; omega
    have hAD2 : (A ∩ D).card = 2 := by
      have hh := card_sdiff_add_card_inter A D
      omega
    obtain ⟨z,hz⟩ := hp
    have hzxy : z = x ∨ z = y := by simpa [hOxy] using hAO hz
    rcases hzxy with rfl|rfl
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hAT,(mem_sdiff.mp hz).1,hAD2⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hAT,(mem_sdiff.mp hz).1,hAD2⟩))
  have hcap : (T.filter (fun A => ¬ A ⊆ D)).card ≤ 7 := by
    have h := card_le_card out
    have h' := card_union_le (L x ∪ L y) B
    have h'' := card_union_le (L x) (L y)
    have hx := cardL _ hxo
    have hy := cardL _ hyo
    omega
  have heq : T \ G = T.filter (fun A => ¬ A ⊆ D) := by
    ext A
    simp only [G,mem_sdiff,mem_filter]
    tauto
  have tpart := card_sdiff_of_subset (show G ⊆ T from filter_subset ..)
  rw [heq] at tpart
  constructor
  · change T.card ≤ 27
    have gl : G.card ≤ T.card := card_le_card (filter_subset ..)
    omega
  · constructor
    · simpa only [T,filter_filter] using hcap
    · apply (card_le_card ?_).trans cardB
      intro A ha
      obtain ⟨haF,ha3,haI⟩ := mem_filter.mp ha
      have j := card_sdiff_add_card_inter A D
      have hs : A \ D ⊆ O := fun z hz =>
        mem_sdiff.mpr ⟨hsub A haF (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩
      have he : A \ D = O := eq_of_subset_of_card_le hs (by omega)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨haF,ha3⟩,he ▸ sdiff_subset⟩

theorem eight_dense_six_triple_caps (F : Finset (Finset V)) (U D : Finset V)
    (hU : U.card = 8) (hd : D.card = 6) (hDU : D ⊆ U)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hqin : ∀ A ∈ F, A.card = 4 → A ⊆ D) :
    (F.filter (fun A => A.card = 3)).card ≤ 27 ∧
    (F.filter (fun A => A.card = 3 ∧ ¬ A ⊆ D)).card ≤ 7 := by
  obtain ⟨ht,ho,_⟩ := eight_dense_six_triple_caps_full F U D hU hd hDU hsub hu hqin
  exact ⟨ht,ho⟩

#print axioms eight_dense_six_triple_caps
end UnionClosedBoundary
