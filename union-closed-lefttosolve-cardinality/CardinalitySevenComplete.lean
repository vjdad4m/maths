import CardinalitySevenAverageAnchor
import Mathlib.Tactic.Linarith

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Full analytic seven-element result once singleton and pair members
are excluded. Average the union-partner bound over all three-sets; this
eliminates all large triple layers, without an external certificate. -/
theorem cardinalityWeighted_exact_seven_no_short
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 7)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  by_contra hfail
  let T := F.filter (fun A => A.card = 3)
  let D := F.filter (fun A => A.card = 4)
  let R := F.filter (fun A => A.card = 5)
  let S := F.filter (fun A => A.card = 6)
  let Z := F.filter (fun A => A.card = 0)
  let w (A : Finset V) : ℤ := ∑ k ∈ U, contribution k A
  have tFacts (A : Finset V) (ha : A ∈ T) : A ⊆ U ∧ A.card = 3 :=
    ⟨hsub A (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have hz : Z.card ≤ 1 := card_le_one.mpr (fun A ha B hb =>
    (card_eq_zero.mp (mem_filter.mp ha).2).trans (card_eq_zero.mp (mem_filter.mp hb).2).symm)
  have total : (∑ A ∈ F, w A) ≤ -7 := by
    have hk (k : V) (_ : k ∈ U) : score F k ≤ -1 := by
      have h : score F k < 0 := lt_of_not_ge (fun hh => hfail ⟨k,(score_nonneg_iff F k).1 hh⟩)
      omega
    have hh := sum_le_sum hk
    simp only [sum_const,nsmul_eq_mul,hU] at hh
    have j : (∑ k ∈ U, score F k) ≤ -7 := by omega
    simpa only [score,sum_comm (s := U) (t := F)] using j
  have one : F.filter (fun A => A = U) = {U} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact htop
  have ranks (A : Finset V) (ha : A ∈ F) :
      A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨ A.card = 6 ∨ A.card = 7 := by
    have hle := card_le_card (hsub A ha)
    by_cases hn : A.Nonempty
    · have := hshort A ha hn
      omega
    · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn))
  have wEq (A : Finset V) (ha : A ∈ F) :
      w A = (if A = U then 49 else 0) + (if A.card = 0 then -7 else 0) +
      (if A.card = 3 then -7 else 0) + (if A.card = 4 then 1 else 0) +
      (if A.card = 5 then 13 else 0) + (if A.card = 6 then 29 else 0) := by
    have he : A = U ↔ A.card = 7 := by
      constructor
      · rintro rfl
        exact hU
      · intro e
        exact eq_of_subset_of_card_le (hsub A ha) (by omega)
    dsimp [w]
    rw [sum_contribution U A (hsub A ha),hU]
    simp only [he]
    rcases ranks A ha with r|r|r|r|r|r <;> rw [r] <;> decide
  rw [sum_congr rfl wEq] at total
  simp only [sum_add_distrib,← sum_filter,one,sum_const,nsmul_eq_mul] at total
  change (1 : ℤ)*49 + (Z.card : ℤ)*(-7) + (T.card : ℤ)*(-7) +
    (D.card : ℤ)*1 + (R.card : ℤ)*13 + (S.card : ℤ)*29 ≤ -7 at total
  have budget : 49 + D.card + 13*R.card + 29*S.card ≤ 7*T.card := by omega
  by_cases hz6 : ∀ A ∈ F, A.card ≠ 6
  · exact hfail (cardinalityWeighted_seven_no_six F U htop hU hsub hu hshort hz6)
  have s1 : 1 ≤ S.card := by
    by_contra hh
    have he : S = ∅ := card_eq_zero.mp (by omega)
    apply hz6
    intro A ha he6
    have mem : A ∈ S := mem_filter.mpr ⟨ha,he6⟩
    simp [he] at mem
  have unionRange (A : Finset V) (ha : A ∈ T) (B : Finset V) (hb : B ∈ T) (hne : A ≠ B) :
      (A ∪ B).card = 4 ∨ (A ∪ B).card = 5 ∨ (A ∪ B).card = 6 := by
    have ha3 := (tFacts A ha).2
    have hb3 := (tFacts B hb).2
    have hgt := card_union_gt_of_same_card A B (ha3.trans hb3.symm) hne
    have hJ := card_union_add_card_inter A B
    omega
  let P := mixedPairs T T
  have hpL := mixedPairs_lower T T U 3 3 tFacts tFacts
  rw [hU] at hpL
  norm_num [Nat.choose] at hpL
  let cnt (A : Finset V) := (P.filter (fun p => p.1 ∪ p.2 = A)).card
  have prop (p : Finset V × Finset V) (hp : p ∈ P) :
      p.1 ∪ p.2 ∈ F ∧ ((p.1 ∪ p.2).card = 4 ∨ (p.1 ∪ p.2).card = 5 ∨ (p.1 ∪ p.2).card = 6) := by
    obtain ⟨hh,hn⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hh
    have hne : p.1 ≠ p.2 := fun e => hn (e ▸ Subset.rfl)
    exact ⟨hu _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1,unionRange _ ha _ hb hne⟩
  have each (A : Finset V) (_ : A ∈ F) : cnt A ≤
      (if A.card = 4 then 12 else 0) + (if A.card = 5 then 30 else 0) + (if A.card = 6 then 20 else 0) := by
    have fiber := properPairs_fiber_le T U A 3 (fun X hX => (tFacts X hX).2)
    have inclusion : P.filter (fun p => p.1 ∪ p.2 = A) ⊆
        (properPairs T U).filter (fun p => p.1 ∪ p.2 = A) := by
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨hm,hn⟩ := mem_filter.mp hp
      have hh := (prop p hp).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hm,fun e => hn (e ▸ Subset.rfl),?_⟩,he⟩
      intro e
      rw [e,hU] at hh
      omega
    have b := (card_le_card inclusion).trans fiber
    change cnt A ≤ _ at b
    by_cases hA4 : A.card = 4
    · rw [hA4] at b ⊢
      norm_num [Nat.choose] at b ⊢
      exact b
    by_cases hA5 : A.card = 5
    · rw [hA5] at b ⊢
      norm_num [Nat.choose] at b ⊢
      exact b
    by_cases hA6 : A.card = 6
    · rw [hA6] at b ⊢
      norm_num [Nat.choose] at b ⊢
      exact b
    have hz' : cnt A = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp'
      obtain ⟨hp',he⟩ := mem_filter.mp hp'
      have hh := (prop p hp').2
      rw [he] at hh
      exact hh.elim hA4 (fun h => h.elim hA5 hA6)
    rw [hz']
    exact Nat.zero_le _
  have sums := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib] at sums
  simp only [← sum_filter,sum_const,nsmul_eq_mul] at sums
  change (∑ A ∈ F, cnt A) ≤ D.card*12 + R.card*30 + S.card*20 at sums
  have eq : P.card = ∑ A ∈ F, cnt A := card_eq_sum_card_fiberwise (fun p hp => (prop p hp).1)
  rw [← eq] at sums
  have pp : T.card*T.card ≤ D.card*12 + R.card*30 + S.card*20 + T.card :=
    hpL.trans (Nat.add_le_add_right sums _)
  have bI : (49 : ℤ) + (D.card : ℤ) + 13*(R.card : ℤ) + 29*(S.card : ℤ) ≤
    7*(T.card : ℤ) := by exact_mod_cast budget
  have pI : (T.card : ℤ)*(T.card : ℤ) ≤ (D.card : ℤ)*12 + (R.card : ℤ)*30 +
      (S.card : ℤ)*20 + (T.card : ℤ) := by exact_mod_cast pp
  have strong : (T.card : ℤ)*(T.card : ℤ) + 588 + 126*(R.card : ℤ) + 328*(S.card : ℤ) ≤
      85*(T.card : ℤ) := by nlinarith only [bI,pI]
  have t35 : T.card ≤ 35 := by
    calc
      _ ≤ (U.powersetCard 3).card := card_le_card (fun A ha => mem_powersetCard.mpr (tFacts A ha))
      _ = 35 := by rw [card_powersetCard,hU]; decide
  have avg := tripleFamily_average_anchor T R S U hU tFacts
    (fun A ha => (mem_filter.mp ha).2) (fun A ha => (mem_filter.mp ha).2) (by
      intro A ha X hx hne
      have hf := hu A (mem_filter.mp ha).1 X (mem_filter.mp hx).1
      rcases unionRange A ha X hx hne.symm with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl (mem_filter.mpr ⟨hf,h⟩))
      · exact Or.inr (Or.inr (mem_filter.mpr ⟨hf,h⟩)))
  have avgI : (T.card : ℤ)*(T.card : ℤ) ≤ (13+(S.card : ℤ))*(T.card : ℤ) + 30*(R.card : ℤ) := by
    exact_mod_cast avg
  have tI : (T.card : ℤ) ≤ 35 := by exact_mod_cast t35
  have qI : (0 : ℤ) ≤ D.card := by positivity
  have eqS : S.card = 1 := by
    by_contra hh
    have s2 : (2 : ℤ) ≤ S.card := by exact_mod_cast (show 2 ≤ S.card by omega)
    have prod := mul_nonneg (sub_nonneg.mpr s2) (show 0 ≤ (870 : ℤ)-13*(T.card : ℤ) by omega)
    nlinarith only [avgI,bI,qI,prod,sq_nonneg (26*(T.card : ℤ)-405)]
  have seq : (S.card : ℤ) = 1 := by exact_mod_cast eqS
  rw [seq] at avgI strong
  have ht17 : T.card ≤ 17 := by
    by_contra h
    have t18 : (18 : ℤ) ≤ T.card := by exact_mod_cast (show 18 ≤ T.card by omega)
    have prod := mul_nonneg (sub_nonneg.mpr t18) (show 0 ≤ (T.card : ℤ)-10 by omega)
    nlinarith only [strong,avgI,prod,t18]
  exact hfail (cardinalityWeighted_seven_at_most_seventeen_triples F U htop hU hsub hu hshort ht17)

#print axioms cardinalityWeighted_exact_seven_no_short

/-- The cardinality-weighted union-closed conjecture on at most seven elements. -/
theorem cardinalityWeighted_seven (F : Finset (Finset V))
    (hne : ∃ A ∈ F, A.Nonempty)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hU : (F.biUnion id).card ≤ 7) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  by_cases h6 : (F.biUnion id).card ≤ 6
  · exact cardinalityWeighted_six F hne hu h6
  have h7 : (F.biUnion id).card = 7 := by omega
  by_cases h1 : ∃ x : V, ({x} : Finset V) ∈ F
  · obtain ⟨x,hx⟩ := h1
    apply cardinalityWeighted_toggle F {x} x hx (by simp) hu
    intro A hA
    simpa using (mem_filter.mp hA).2
  by_cases h2 : ∃ x y : V, x ≠ y ∧ ({x,y} : Finset V) ∈ F
  · obtain ⟨x,y,hxy,hp⟩ := h2
    exact cardinalityWeighted_of_pair F hxy hp hu
  have hm (S : Finset (Finset V)) (hSF : S ⊆ F) (hS : S.Nonempty) : S.biUnion id ∈ F := by
    induction S using Finset.induction_on with
    | empty => simp at hS
    | insert A S _ ih =>
      rw [biUnion_insert]
      by_cases hh : S.Nonempty
      · exact hu A (hSF (mem_insert_self A S)) _ (ih (subset_insert _ _ |>.trans hSF) hh)
      · have eq : S = ∅ := not_nonempty_iff_eq_empty.mp hh
        simpa [eq] using hSF (mem_insert_self A S)
  obtain ⟨A,hA,_⟩ := hne
  have htop := hm F Subset.rfl ⟨A,hA⟩
  have hsub (A : Finset V) (hA : A ∈ F) : A ⊆ F.biUnion id := subset_biUnion_of_mem id hA
  apply cardinalityWeighted_exact_seven_no_short F _ htop h7 hsub hu
  intro B hB hBne
  rcases (show 1 ≤ B.card from card_pos.mpr hBne) with hpos
  by_contra h
  rcases (show B.card = 1 ∨ B.card = 2 by omega) with hc | hc
  · obtain ⟨x,rfl⟩ := card_eq_one.mp hc
    exact h1 ⟨x,hB⟩
  · obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
    exact h2 ⟨x,y,hxy,hB⟩

#print axioms cardinalityWeighted_seven

end UnionClosedBoundary

