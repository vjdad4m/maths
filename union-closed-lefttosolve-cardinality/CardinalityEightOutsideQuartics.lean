import CardinalitySevenComplete

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Intersect the family with the complement of the outside point.
The seven-point winner continues to win if proper outside members are
quartics or quintics and quintics outnumber quartics. At most one quintic
misses the winner; each further quintic pays for one missing quartic. -/
theorem cardinalityWeighted_eight_outside_quartics_outnumbered
    (F : Finset (Finset V)) (U C : Finset V) (x : V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hcF : C ∈ F) (hc : C.card = 7)
    (hxU : x ∈ U) (hxC : x ∉ C)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hout : ∀ A ∈ F, x ∈ A → A ≠ U → A.card = 4 ∨ A.card = 5)
    (hcounts : (F.filter (fun A => x ∈ A ∧ A.card = 4)).card <
      (F.filter (fun A => x ∈ A ∧ A.card = 5)).card) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let I := F.filter (fun A => x ∉ A)
  let O := F.filter (fun A => x ∈ A)
  have hb : (I.biUnion id).card ≤ 7 := by
    have hsubset : I.biUnion id ⊆ U.erase x := by
      intro y hy
      obtain ⟨A,hA,hyA⟩ := mem_biUnion.mp hy
      obtain ⟨ha,hax⟩ := mem_filter.mp hA
      exact mem_erase.mpr ⟨fun h => hax (h ▸ hyA),hsub A ha hyA⟩
    have h := card_le_card hsubset
    rwa [card_erase_of_mem hxU,hU] at h
  obtain ⟨k,hk⟩ := cardinalityWeighted_seven I
    ⟨C,mem_filter.mpr ⟨hcF,hxC⟩,card_pos.mp (by omega)⟩
    (fun A hA B hB => by
      obtain ⟨ha,hax⟩ := mem_filter.mp hA
      obtain ⟨hb,hbx⟩ := mem_filter.mp hB
      exact mem_filter.mpr ⟨hu A ha B hb,by simp [hax,hbx]⟩) hb
  have hi := (score_nonneg_iff I k).2 hk
  have hkc : k ∈ U := by
    by_contra hn
    have hna : ∀ A ∈ I, k ∉ A := fun A hA ha => hn (hsub A (mem_filter.mp hA).1 ha)
    have hC : C ∈ I := mem_filter.mpr ⟨hcF,hxC⟩
    have hzero : I.filter (fun A => k ∈ A) = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun A hA => hna A (mem_filter.mp hA).1 (mem_filter.mp hA).2)
    have hpos : 0 < ∑ A ∈ I.filter (fun A => k ∉ A), (A.card + 1) :=
      sum_pos' (fun _ _ => Nat.zero_le _) ⟨C,mem_filter.mpr ⟨hC,hna C hC⟩,by omega⟩
    rw [hzero,sum_empty] at hk
    omega
  have hOU : U ∈ O := mem_filter.mpr ⟨htop,hxU⟩
  let Q := F.filter (fun A => x ∈ A ∧ A.card = 4)
  let P := F.filter (fun A => x ∈ A ∧ A.card = 5)
  have hparts : O.erase U = Q ∪ P := by
    ext A
    simp only [O, Q, P, mem_erase, mem_filter, mem_union]
    constructor
    · rintro ⟨hne,ha,hx⟩
      rcases hout A ha hx hne with h | h
      · exact Or.inl ⟨ha,hx,h⟩
      · exact Or.inr ⟨ha,hx,h⟩
    · rintro (⟨ha,hx,h⟩ | ⟨ha,hx,h⟩)
      all_goals exact ⟨fun he => by subst A; omega,ha,hx⟩
  have hdis : Disjoint Q P := by
    apply disjoint_left.mpr
    intro A hA hB
    have h4 := (mem_filter.mp hA).2.2
    have h5 := (mem_filter.mp hB).2.2
    omega
  have hQ : -(5 * (Q.card : ℤ)) ≤ ∑ A ∈ Q, contribution k A := by
    calc
      _ = ∑ _A ∈ Q, (-5 : ℤ) := by simp; ring
      _ ≤ _ := by
        apply sum_le_sum
        intro A hA
        have h4 := (mem_filter.mp hA).2.2
        by_cases hkA : k ∈ A <;> simp [contribution,hkA,h4]
  let N := P.filter (fun A => k ∉ A)
  let Y := P.filter (fun A => ¬ k ∉ A)
  have hn1 : N.card ≤ 1 := by
    apply card_le_one.mpr
    intro A hA B hB
    obtain ⟨ha,hak⟩ := mem_filter.mp hA
    obtain ⟨hb,hbk⟩ := mem_filter.mp hB
    obtain ⟨haf,hax,ha5⟩ := mem_filter.mp ha
    obtain ⟨hbf,hbx,hb5⟩ := mem_filter.mp hb
    have hr : A ∪ B ≠ U := fun he => by
      have hh : k ∈ A ∪ B := he ▸ hkc
      exact (mem_union.mp hh).elim hak hbk
    have hge : A.card ≤ (A ∪ B).card := card_le_card subset_union_left
    have hp := hout _ (hu A haf B hbf) (mem_union_left _ hax) hr
    have hl : A = A ∪ B := eq_of_subset_of_card_le subset_union_left (by omega)
    have hs : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (by omega)
    exact hl.trans hs.symm
  have hN : ∑ A ∈ N, contribution k A = (N.card : ℤ) * (-6) := by
    calc
      _ = ∑ _A ∈ N, (-6 : ℤ) := sum_congr rfl (fun A hA => by
        obtain ⟨ha,hak⟩ := mem_filter.mp hA
        simp [contribution,hak,(mem_filter.mp ha).2.2])
      _ = _ := by simp
  have hY : ∑ A ∈ Y, contribution k A = (Y.card : ℤ) * 5 := by
    calc
      _ = ∑ _A ∈ Y, (5 : ℤ) := sum_congr rfl (fun A hA => by
        obtain ⟨ha,hak⟩ := mem_filter.mp hA
        have hkA : k ∈ A := by simpa using hak
        simp [contribution,hkA,(mem_filter.mp ha).2.2])
      _ = _ := by simp
  have hpartsP : N.card + Y.card = P.card := card_filter_add_card_filter_not (fun A => k ∉ A)
  have hOS : 0 ≤ score O k := by
    unfold score
    rw [← sum_erase_add _ _ hOU,hparts,sum_union hdis]
    have htopc : contribution k U = 8 := by simp [contribution,hkc,hU]
    rw [htopc,← sum_filter_add_sum_filter_not P (fun A => k ∉ A)]
    change 0 ≤ (∑ A ∈ Q, contribution k A) +
      ((∑ A ∈ N, contribution k A) + (∑ A ∈ Y, contribution k A)) + 8
    rw [hN,hY]
    have hiN : (N.card : ℤ) ≤ 1 := by exact_mod_cast hn1
    have hiP : (N.card : ℤ) + (Y.card : ℤ) = P.card := by exact_mod_cast hpartsP
    have hiQP : (Q.card : ℤ) < P.card := by exact_mod_cast hcounts
    omega
  refine ⟨k,(score_nonneg_iff F k).1 ?_⟩
  unfold score at *
  rw [← sum_filter_add_sum_filter_not F (fun A => x ∈ A)]
  exact add_nonneg hOS hi

#print axioms cardinalityWeighted_eight_outside_quartics_outnumbered
end UnionClosedBoundary
