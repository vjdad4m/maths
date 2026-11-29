import CardinalitySevenComplete

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem incidence_pair_sum (P : Finset (Finset V)) (D : Finset V)
    (r : Nat) (hp : ∀ A ∈ P, A ⊆ D ∧ A.card = r) :
    (∑ e ∈ D.powersetCard 2, (P.filter (fun A => e ⊆ A)).card) =
      (r.choose 2) * P.card := by
  classical
  calc
    _ = ∑ e ∈ D.powersetCard 2, ∑ A ∈ P, (if e ⊆ A then 1 else 0) := by
      apply sum_congr rfl
      intro e _
      rw [← sum_filter]
      simp
    _ = ∑ A ∈ P, ∑ e ∈ D.powersetCard 2, (if e ⊆ A then 1 else 0) := sum_comm
    _ = ∑ _A ∈ P, r.choose 2 := by
      apply sum_congr rfl
      intro A ha
      obtain ⟨hAD,hAr⟩ := hp A ha
      have h := show (D.powersetCard 2).filter (fun e => e ⊆ A) = A.powersetCard 2 by
        ext e
        simp only [mem_filter,mem_powersetCard]
        exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hAD,h.2⟩,h.1⟩⟩
      rw [← sum_filter,h]
      simp [card_powersetCard,hAr]
    _ = _ := by simp [Nat.mul_comm]

/-- If two distinct triples share a pair, their union is a quartic.
For each fixed pair, all incident triples except one can be charged
injectively to quartics containing that pair. -/
theorem three_triples_le_pairs_plus_six_quartics
    (T Q : Finset (Finset V)) (D : Finset V)
    (hT : ∀ A ∈ T, A ⊆ D ∧ A.card = 3)
    (hQ : ∀ A ∈ Q, A ⊆ D ∧ A.card = 4)
    (hu : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A ∩ B).card = 2 → A ∪ B ∈ Q) :
    3 * T.card ≤ D.card.choose 2 + 6 * Q.card := by
  classical
  have per (e : Finset V) (he : e ∈ D.powersetCard 2) :
      (T.filter (fun A => e ⊆ A)).card ≤ 1 + (Q.filter (fun A => e ⊆ A)).card := by
    let L := T.filter (fun A => e ⊆ A)
    let R := Q.filter (fun A => e ⊆ A)
    by_cases hno : L = ∅
    · change L.card ≤ 1 + R.card
      simp [hno]
    obtain ⟨B,hB⟩ := nonempty_iff_ne_empty.mpr hno
    obtain ⟨hBT,heB⟩ := mem_filter.mp hB
    have he2 := (mem_powersetCard.mp he).2
    have inter_pair (A : Finset V) (ha : A ∈ L.erase B) : A ∩ B = e := by
      obtain ⟨hab,hal⟩ := mem_erase.mp ha
      obtain ⟨hat,hea⟩ := mem_filter.mp hal
      have hei : e ⊆ A ∩ B := subset_inter hea heB
      have hil := card_le_card hei
      have hia := card_le_card (inter_subset_left : A ∩ B ⊆ A)
      have ha3 := (hT A hat).2
      have hb3 := (hT B hBT).2
      have hn : (A ∩ B).card ≠ 3 := by
        intro h3
        have hEA : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by omega)
        have hEB : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by omega)
        exact hab (hEA.symm.trans hEB)
      exact (eq_of_subset_of_card_le hei (by omega)).symm
    have im : (L.erase B).card ≤ R.card := by
      apply card_le_card_of_injOn (fun A => A ∪ B)
      · intro A ha
        obtain ⟨hNe,hal⟩ := mem_erase.mp ha
        obtain ⟨hAT,hEA⟩ := mem_filter.mp hal
        exact mem_filter.mpr ⟨hu A hAT B hBT hNe (by rw [inter_pair A ha,he2]),hEA.trans subset_union_left⟩
      · intro A hA C hC hEQ
        have recover (X : Finset V) (hx : X ∈ L.erase B) : (X ∪ B) \ B ∪ e = X := by
          rw [← inter_pair X hx]
          ext y
          simp only [mem_union,mem_sdiff,mem_inter]
          tauto
        change A ∪ B = C ∪ B at hEQ
        exact (recover A hA).symm.trans (hEQ ▸ recover C hC)
    rw [card_erase_of_mem hB] at im
    change L.card ≤ 1 + R.card
    have hPos := card_pos.mpr ⟨B,hB⟩
    omega
  have hs := sum_le_sum per
  rw [sum_add_distrib,incidence_pair_sum T D 3 hT,incidence_pair_sum Q D 4 hQ,
    sum_const,card_powersetCard,nsmul_eq_mul,mul_one] at hs
  exact hs

#print axioms three_triples_le_pairs_plus_six_quartics
end UnionClosedBoundary
