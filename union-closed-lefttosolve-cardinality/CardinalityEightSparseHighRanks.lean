import CardinalitySevenComplete

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- With at most one rank-five and one rank-six member, quartics split
into the quartics of that quintic, at most three more in the six-set, and
at most four whose pairs are disjoint as two-element subsets. -/
theorem eight_quartics_one_five_one_six
    (F : Finset (Finset V)) (U P S : Finset V)
    (hU : U.card = 8) (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (_hp : P.card ≤ 5) (hs : S.card ≤ 6)
    (h5 : ∀ A ∈ F, A.card = 5 → A = P)
    (h6 : ∀ A ∈ F, A.card = 6 → A = S) :
    (F.filter (fun A => A.card = 4)).card ≤ (P.card).choose 4 + 7 := by
  classical
  let Q := F.filter (fun A => A.card = 4)
  let I := Q.filter (fun A => A ⊆ P)
  let J := (Q \ I).filter (fun A => A ⊆ S)
  let K := (Q \ I) \ J
  have hIQ : I ⊆ Q := filter_subset _ _
  have hJI : J ⊆ Q \ I := filter_subset _ _
  have splitQ : Q.card = I.card + J.card + K.card := by
    dsimp only [K]
    rw [card_sdiff_of_subset hJI,card_sdiff_of_subset hIQ]
    have h₁ := card_le_card hJI
    have h₂ := card_le_card hIQ
    rw [card_sdiff_of_subset hIQ] at h₁
    omega
  have hI : I.card ≤ P.card.choose 4 := by
    rw [← card_powersetCard]
    exact card_le_card (fun A hA => mem_powersetCard.mpr
      ⟨(mem_filter.mp hA).2,(mem_filter.mp (mem_filter.mp hA).1).2⟩)
  have rest (A : Finset V) (ha : A ∈ Q \ I) : A ∈ F ∧ A.card = 4 ∧ ¬ A ⊆ P := by
    obtain ⟨hQ,hni⟩ := mem_sdiff.mp ha
    exact ⟨(mem_filter.mp hQ).1,(mem_filter.mp hQ).2,fun h => hni (mem_filter.mpr ⟨hQ,h⟩)⟩
  have gj (A : Finset V) (ha : A ∈ J) := rest A (mem_filter.mp ha).1
  have js (A : Finset V) (ha : A ∈ J) : A ⊆ S := (mem_filter.mp ha).2
  have nocoin (A B : Finset V) (_ha : A ∈ F) (ha4 : A.card = 4) (hb4 : B.card = 4)
      (hne : A ≠ B) : 5 ≤ (A ∪ B).card := by
    by_contra! h
    have xa : A = A ∪ B := eq_of_subset_of_card_le subset_union_left (by omega)
    have xb : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (by omega)
    exact hne (xa.trans xb.symm)
  have hJ : J.card ≤ 3 := by
    by_cases hj : J.card ≤ 1
    · omega
    have eqUnion (A B : Finset V) (ha : A ∈ J) (hb : B ∈ J) (hn : A ≠ B) :
        A ∪ B = S := by
      obtain ⟨haf,ha4,hap⟩ := gj A ha
      obtain ⟨hbf,hb4,_⟩ := gj B hb
      have hc := nocoin A B haf ha4 hb4 hn
      have hne : (A ∪ B).card ≠ 5 := fun he =>
        hap (h5 _ (hu _ haf _ hbf) he ▸ subset_union_left)
      have hcard := card_le_card (union_subset (js A ha) (js B hb))
      exact h6 _ (hu _ haf _ hbf) (by omega)
    obtain ⟨A,hA⟩ := card_pos.mp (by omega : 0 < J.card)
    have hj' : 0 < (J.erase A).card := by rw [card_erase_of_mem hA]; omega
    obtain ⟨B,hB⟩ := card_pos.mp hj'
    obtain ⟨hBA,hBJ⟩ := mem_erase.mp hB
    have hs6 : S.card = 6 := by
      have hh := nocoin B A (gj B hBJ).1 (gj B hBJ).2.1 (gj A hA).2.1 hBA
      have hne5 : (B ∪ A).card ≠ 5 := fun he =>
        (gj B hBJ).2.2 (h5 _ (hu _ (gj B hBJ).1 _ (gj A hA).1) he ▸ subset_union_left)
      rw [eqUnion B A hBJ hA hBA] at hh hne5
      omega
    have hdis : (↑J : Set (Finset V)).PairwiseDisjoint (fun A => S \ A) := by
      intro A ha B hb hn
      have e := eqUnion A B ha hb hn
      refine disjoint_left.mpr (fun x hx hy => ?_)
      have hh : x ∈ A ∪ B := e.symm ▸ (mem_sdiff.mp hx).1
      exact (mem_union.mp hh).elim (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2
    have hcap : J.biUnion (fun A => S \ A) ⊆ S := by
      intro x hx
      obtain ⟨A,_,hA⟩ := mem_biUnion.mp hx
      exact (mem_sdiff.mp hA).1
    have hc := card_le_card hcap
    rw [card_biUnion hdis] at hc
    have each (B : Finset V) (hB : B ∈ J) : (S \ B).card = 2 := by
      rw [card_sdiff_of_subset (js B hB),hs6,(gj B hB).2.1]
    rw [sum_congr rfl each,sum_const,nsmul_eq_mul,hs6] at hc
    change J.card * 2 ≤ 6 at hc
    omega
  have kdata (A : Finset V) (hA : A ∈ K) :
      A ∈ F ∧ A.card = 4 ∧ ¬ A ⊆ P ∧ ¬ A ⊆ S := by
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hA
    exact ⟨(rest A ha).1,(rest A ha).2.1,(rest A ha).2.2,fun h =>
      hn (mem_filter.mpr ⟨ha,h⟩)⟩
  have hK : K.card ≤ 4 := by
    have hdis : (↑K : Set (Finset V)).PairwiseDisjoint (fun A => A.powersetCard 2) := by
      intro A ha B hb hn
      obtain ⟨haf,ha4,hap,has⟩ := kdata A ha
      obtain ⟨hbf,hb4,_,_⟩ := kdata B hb
      refine disjoint_left.mpr (fun X hxA hxB => ?_)
      obtain ⟨hxA,hx2⟩ := mem_powersetCard.mp hxA
      obtain ⟨hxB,_⟩ := mem_powersetCard.mp hxB
      have hle := card_le_card (subset_inter hxA hxB)
      have hge := nocoin A B haf ha4 hb4 hn
      have hi := card_union_add_card_inter A B
      rcases (show (A ∪ B).card = 5 ∨ (A ∪ B).card = 6 by omega) with h|h
      · exact hap (h5 _ (hu _ haf _ hbf) h ▸ subset_union_left)
      · exact has (h6 _ (hu _ haf _ hbf) h ▸ subset_union_left)
    have hle : K.biUnion (fun A => A.powersetCard 2) ⊆ U.powersetCard 2 := by
      intro x hx
      obtain ⟨A,hA,hx⟩ := mem_biUnion.mp hx
      obtain ⟨hx,he⟩ := mem_powersetCard.mp hx
      exact mem_powersetCard.mpr ⟨hx.trans (hsub _ (kdata A hA).1),he⟩
    have hc := card_le_card hle
    rw [card_biUnion hdis,card_powersetCard,hU] at hc
    have each (A : Finset V) (hA : A ∈ K) : (A.powersetCard 2).card = 6 := by
      rw [card_powersetCard,(kdata A hA).2.1]; decide
    rw [sum_congr rfl each,sum_const,nsmul_eq_mul] at hc
    change K.card * 6 ≤ 28 at hc
    omega
  change Q.card ≤ P.card.choose 4 + 7
  omega

#print axioms eight_quartics_one_five_one_six
end UnionClosedBoundary
