import CardinalitySevenComplete

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem incidence_triple_sum (P : Finset (Finset V)) (D : Finset V)
    (r : Nat) (hp : ∀ A ∈ P, A ⊆ D ∧ A.card = r) :
    (∑ e ∈ D.powersetCard 3, (P.filter (fun A => e ⊆ A)).card) =
      (r.choose 3) * P.card := by
  classical
  calc
    _ = ∑ e ∈ D.powersetCard 3, ∑ A ∈ P, (if e ⊆ A then 1 else 0) := by
      apply sum_congr rfl
      intro e _
      rw [← sum_filter]
      simp
    _ = ∑ A ∈ P, ∑ e ∈ D.powersetCard 3, (if e ⊆ A then 1 else 0) := sum_comm
    _ = ∑ _A ∈ P, r.choose 3 := by
      apply sum_congr rfl
      intro A ha
      obtain ⟨hAD,hAr⟩ := hp A ha
      have h := show (D.powersetCard 3).filter (fun e => e ⊆ A) = A.powersetCard 3 by
        ext e
        simp only [mem_filter,mem_powersetCard]
        exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hAD,h.2⟩,h.1⟩⟩
      rw [← sum_filter,h]
      simp [card_powersetCard,hAr]
    _ = _ := by simp [Nat.mul_comm]

/-- Count repeated triple incidences using the actual number of quartics
inside each quintic, rather than reserving ten charges for every quintic. -/
theorem quartics_refined_quintic_incidence
    (T Q : Finset (Finset V)) (D : Finset V)
    (hT : ∀ A ∈ T, A ⊆ D ∧ A.card = 4)
    (_hQ : ∀ A ∈ Q, A ⊆ D ∧ A.card = 5)
    (hu : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A ∩ B).card = 3 → A ∪ B ∈ Q) :
    4 * T.card ≤ D.card.choose 3 +
      ∑ W ∈ Q, ((T.filter (fun A => A ⊆ W)).card).choose 2 := by
  classical
  let K := D.powersetCard 3
  let linked (e W : Finset V) : Prop :=
    ∃ A ∈ T, ∃ B ∈ T, A ≠ B ∧ A ∪ B = W ∧ A ∩ B = e
  let R (e : Finset V) := Q.filter (linked e)
  have per (e : Finset V) (he : e ∈ K) :
      (T.filter (fun A => e ⊆ A)).card ≤ 1 + (R e).card := by
    let L := T.filter (fun A => e ⊆ A)
    change L.card ≤ 1 + (R e).card
    by_cases hno : L = ∅
    · simp [hno]
    obtain ⟨B,hB⟩ := nonempty_iff_ne_empty.mpr hno
    obtain ⟨hBT,heB⟩ := mem_filter.mp hB
    have he3 := (mem_powersetCard.mp he).2
    have inter_pair (A : Finset V) (ha : A ∈ L.erase B) : A ∩ B = e := by
      obtain ⟨hab,hal⟩ := mem_erase.mp ha
      obtain ⟨hat,hea⟩ := mem_filter.mp hal
      have hei : e ⊆ A ∩ B := subset_inter hea heB
      have hil := card_le_card hei
      have hia := card_le_card (inter_subset_left : A ∩ B ⊆ A)
      have ha4 := (hT A hat).2
      have hb4 := (hT B hBT).2
      have hn : (A ∩ B).card ≠ 4 := by
        intro h
        have hEA : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by omega)
        have hEB : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by omega)
        exact hab (hEA.symm.trans hEB)
      exact (eq_of_subset_of_card_le hei (by omega)).symm
    have im : (L.erase B).card ≤ (R e).card := by
      apply card_le_card_of_injOn (fun A => A ∪ B)
      · intro A ha
        obtain ⟨hNe,hal⟩ := mem_erase.mp ha
        obtain ⟨hAT,_⟩ := mem_filter.mp hal
        exact mem_filter.mpr ⟨hu A hAT B hBT hNe (by rw [inter_pair A ha,he3]),
          ⟨A,hAT,B,hBT,hNe,rfl,inter_pair A ha⟩⟩
      · intro A hA C hC he
        have recover (X : Finset V) (hx : X ∈ L.erase B) : (X ∪ B) \ B ∪ e = X := by
          rw [← inter_pair X hx]
          ext y
          simp only [mem_union,mem_sdiff,mem_inter]
          tauto
        change A ∪ B = C ∪ B at he
        exact (recover A hA).symm.trans (he ▸ recover C hC)
    rw [card_erase_of_mem hB] at im
    have hp := card_pos.mpr ⟨B,hB⟩
    omega
  have hswap : ∑ e ∈ K, (R e).card =
      ∑ W ∈ Q, (K.filter (fun e => linked e W)).card := by
    calc
      _ = ∑ e ∈ K, ∑ W ∈ Q, (if linked e W then 1 else 0) := by
        apply sum_congr rfl
        intro e _
        rw [← sum_filter]
        simp [R]
      _ = ∑ W ∈ Q, ∑ e ∈ K, (if linked e W then 1 else 0) := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro W _
        rw [← sum_filter]
        simp
  have final (W : Finset V) (_hW : W ∈ Q) :
      (K.filter (fun e => linked e W)).card ≤ ((T.filter (fun A => A ⊆ W)).card).choose 2 := by
    let Inside := T.filter (fun A => A ⊆ W)
    let parts := Inside.powersetCard 2
    let get (L : Finset (Finset V)) := W.filter (fun v => ∀ A ∈ L, v ∈ A)
    have hs : K.filter (fun e => linked e W) ⊆ parts.image get := by
      intro e he
      obtain ⟨_,A,hA,B,hB,hne,heq,heq'⟩ := mem_filter.mp he
      have haW : A ⊆ W := heq ▸ subset_union_left
      have hbW : B ⊆ W := heq ▸ subset_union_right
      refine mem_image.mpr ⟨{A,B},mem_powersetCard.mpr ⟨?_,by simp [hne]⟩,?_⟩
      · simp [insert_subset_iff,Inside,hA,hB,haW,hbW]
      · rw [← heq']
        ext v
        simp only [get,mem_filter,mem_inter,mem_insert,mem_singleton]
        constructor
        · intro hv
          exact ⟨hv.2 _ (Or.inl rfl),hv.2 _ (Or.inr rfl)⟩
        · intro hv
          refine ⟨haW hv.1,?_⟩
          intro K hh
          rcases hh with rfl | rfl
          · exact hv.1
          · exact hv.2
    exact (card_le_card hs).trans (card_image_le.trans_eq (card_powersetCard 2 Inside))
  have hp := sum_le_sum per
  have hsum := sum_le_sum final
  rw [sum_add_distrib,hswap,sum_const,nsmul_eq_mul,mul_one] at hp
  change (∑ e ∈ D.powersetCard 3, (T.filter (fun A => e ⊆ A)).card) ≤
    (D.powersetCard 3).card + ∑ W ∈ Q, (K.filter (fun e => linked e W)).card at hp
  rw [incidence_triple_sum T D 4 hT,card_powersetCard] at hp
  change 4 * T.card ≤ D.card.choose 3 + ∑ W ∈ Q, (K.filter (fun e => linked e W)).card at hp
  omega

#print axioms quartics_refined_quintic_incidence
end UnionClosedBoundary
