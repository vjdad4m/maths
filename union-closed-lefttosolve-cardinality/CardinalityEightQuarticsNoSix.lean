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

/-- In the absence of six-sets, every two distinct quartics containing
the same pair form a quintic. Each quintic is charged at most twice at
a fixed pair, because the omitted point of an anchored quartic lies
outside that pair. -/
theorem eight_no_six_quartics_bound
    (F : Finset (Finset V)) (U : Finset V) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hn6 : ∀ A ∈ F, A.card ≠ 6) :
    6 * (F.filter (fun A => A.card = 4)).card ≤
      28 + 20*(F.filter (fun A => A.card = 5)).card := by
  classical
  let T := F.filter (fun A => A.card = 4)
  let Q := F.filter (fun A => A.card = 5)
  have factT : ∀ A ∈ T, A ⊆ U ∧ A.card = 4 := by
    intro A h
    exact ⟨hsub A (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have factQ : ∀ A ∈ Q, A ⊆ U ∧ A.card = 5 := by
    intro A h
    exact ⟨hsub A (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have per (e : Finset V) (he : e ∈ U.powersetCard 2) :
      (T.filter (fun A => e ⊆ A)).card ≤ 1 + 2*(Q.filter (fun A => e ⊆ A)).card := by
    let L := T.filter (fun A => e ⊆ A)
    let R := Q.filter (fun A => e ⊆ A)
    change L.card ≤ 1 + 2*R.card
    by_cases hno : L = ∅
    · simp [hno]
    obtain ⟨B,hB⟩ := nonempty_iff_ne_empty.mpr hno
    obtain ⟨hBt,heB⟩ := mem_filter.mp hB
    have hB4 := (factT B hBt).2
    have he2 := (mem_powersetCard.mp he).2
    have hB2 : (B \ e).card = 2 := by rw [card_sdiff_of_subset heB,hB4,he2]
    have reach (A : Finset V) (hA : A ∈ L.erase B) :
        A ∪ B ∈ R ∧ ∃ v ∈ B \ e, (A ∪ B).erase v = A := by
      obtain ⟨hne,hAl⟩ := mem_erase.mp hA
      obtain ⟨hAt,heA⟩ := mem_filter.mp hAl
      have hA4 := (factT A hAt).2
      have hInt := card_union_add_card_inter A B
      have hI := card_le_card (subset_inter heA heB)
      have hUnion := hu A (mem_filter.mp hAt).1 B (mem_filter.mp hBt).1
      have bound := hn6 _ hUnion
      have hlt : 4 < (A ∪ B).card := by
        by_contra! h
        have a := eq_of_subset_of_card_le (show A ⊆ A ∪ B from subset_union_left) (by omega)
        have b := eq_of_subset_of_card_le (show B ⊆ A ∪ B from subset_union_right) (by omega)
        exact hne (a.trans b.symm)
      have h5 : (A ∪ B).card = 5 := by omega
      have hDiff : ((A ∪ B) \ A).card = 1 := by rw [card_sdiff_of_subset subset_union_left,hA4,h5]
      obtain ⟨v,hv⟩ := card_eq_one.mp hDiff
      have hm : v ∈ (A ∪ B) \ A := by rw [hv]; exact mem_singleton_self _
      obtain ⟨hvU,hvA⟩ := mem_sdiff.mp hm
      have hvB := (mem_union.mp hvU).resolve_left hvA
      have hve : v ∉ e := fun h => hvA (heA h)
      have hAerase : (A ∪ B).erase v = A := by
        symm
        apply eq_of_subset_of_card_le (fun z hz => mem_erase.mpr ⟨fun (h : z = v) => hvA (h ▸ hz),mem_union_left _ hz⟩)
        rw [card_erase_of_mem hvU,h5,hA4]
      exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hUnion,h5⟩,heA.trans subset_union_left⟩,
        v,mem_sdiff.mpr ⟨hvB,hve⟩,hAerase⟩
    let g (A : Finset V) : V := if ha : A ∈ L.erase B then Classical.choose (reach A ha).2 else Classical.choice
      (show Nonempty V from ⟨Classical.choose (card_pos.mp (show 0 < e.card by omega))⟩)
    have gp (A : Finset V) (ha : A ∈ L.erase B) :
        g A ∈ B \ e ∧ (A ∪ B).erase (g A) = A := by
      dsimp only [g]
      rw [dif_pos ha]
      exact Classical.choose_spec (reach A ha).2
    have im : (L.erase B).card ≤ (R ×ˢ (B \ e)).card := by
      apply card_le_card_of_injOn (fun A => (A ∪ B,g A))
      · intro A hA
        exact mem_product.mpr ⟨(reach A hA).1,(gp A hA).1⟩
      · intro A hA C hC heq
        have hh := congrArg (fun t : Finset V × V => t.1.erase t.2) heq
        exact (gp A hA).2.symm.trans (hh.trans (gp C hC).2)
    rw [card_erase_of_mem hB,card_product,hB2] at im
    have hn := card_pos.mpr ⟨B,hB⟩
    omega
  have hs := sum_le_sum per
  rw [sum_add_distrib,incidence_pair_sum T U 4 factT,
    ← mul_sum,incidence_pair_sum Q U 5 factQ,sum_const,card_powersetCard,hU,nsmul_eq_mul,mul_one] at hs
  change 6 * T.card ≤ 28 + 2 * (10 * Q.card) at hs
  change 6 * T.card ≤ 28 + 20 * Q.card
  omega

#print axioms eight_no_six_quartics_bound
end UnionClosedBoundary
