import CardinalityEightOutsideCores
import CardinalitySevenComplete

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- The seven-point theorem extends whenever all proper members outside
the seven-set have size five, in the absence of six-sets and other seven-sets.
Distinct outside five-sets have union equal to the whole ground set,
so a winning inside point misses at most one of them. -/
theorem cardinalityWeighted_eight_no_small_outside
    (F : Finset (Finset V)) (U C : Finset V) (x : V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hcF : C ∈ F) (hc : C.card = 7)
    (hxU : x ∈ U) (hxC : x ∉ C)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hout : ∀ A ∈ F, x ∈ A → A ≠ U → A.card = 5) :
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
  let N := (O.erase U).filter (fun A => k ∉ A)
  have hn1 : N.card ≤ 1 := by
    apply card_le_one.mpr
    intro A hA B hB
    obtain ⟨hae,hak⟩ := mem_filter.mp hA
    obtain ⟨hbe,hbk⟩ := mem_filter.mp hB
    obtain ⟨hau,ha⟩ := mem_erase.mp hae
    obtain ⟨hbu,hb⟩ := mem_erase.mp hbe
    obtain ⟨haf,hax⟩ := mem_filter.mp ha
    obtain ⟨hbf,hbx⟩ := mem_filter.mp hb
    have hr : A ∪ B ≠ U := fun he => by
      have hh : k ∈ A ∪ B := he ▸ hkc
      exact (mem_union.mp hh).elim hak hbk
    have h5 := hout _ (hu A haf B hbf) (mem_union_left _ hax) hr
    have ha5 := hout A haf hax hau
    have hb5 := hout B hbf hbx hbu
    have hl : A = A ∪ B := eq_of_subset_of_card_le subset_union_left (by omega)
    have hs : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (by omega)
    exact hl.trans hs.symm
  have hOS : 0 ≤ score O k := by
    unfold score
    rw [← sum_erase_add _ _ hOU]
    have htopc : contribution k U = 8 := by simp [contribution,hkc,hU]
    rw [htopc,← sum_filter_add_sum_filter_not (O.erase U) (fun A => k ∉ A)]
    have hnval : ∑ A ∈ N, contribution k A = (N.card : ℤ) * (-6) := by
      calc
        _ = ∑ A ∈ N, (-6 : ℤ) := sum_congr rfl (fun A hA => by
          obtain ⟨he,hkA⟩ := mem_filter.mp hA
          obtain ⟨hne,ho⟩ := mem_erase.mp he
          obtain ⟨hf,hx⟩ := mem_filter.mp ho
          simp [contribution,hkA,hout A hf hx hne])
        _ = _ := by simp
    have hp : 0 ≤ ∑ A ∈ (O.erase U).filter (fun A => ¬ k ∉ A), contribution k A := by
      apply sum_nonneg
      intro A hA
      have hka : k ∈ A := by simpa using (mem_filter.mp hA).2
      simp [contribution,hka]
    change 0 ≤ (∑ A ∈ N, contribution k A) + _ + 8
    rw [hnval]
    have hin : (N.card : ℤ) ≤ 1 := by exact_mod_cast hn1
    omega
  refine ⟨k,(score_nonneg_iff F k).1 ?_⟩
  unfold score at *
  rw [← sum_filter_add_sum_filter_not F (fun A => x ∈ A)]
  exact add_nonneg hOS hi

#print axioms cardinalityWeighted_eight_no_small_outside
end UnionClosedBoundary
