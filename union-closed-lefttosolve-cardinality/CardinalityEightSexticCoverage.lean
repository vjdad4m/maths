import CardinalityEightNoSixComplete
import CardinalityEightFourteenTriples
import CardinalityEightOneSixCoreQuartics

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- A quartic not covered by any sextic strongly limits the number of triples.
The trace of each triple outside the quartic has size 0, 1, or 3.
Two different singleton traces would force an additional sextic. -/
theorem eight_uncovered_quartic_triple_cap
    (F : Finset (Finset V)) (U Q : Finset V) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hQ : Q ∈ F) (hQ4 : Q.card = 4) (hQD : ∀ D ∈ F, D.card = 6 → ¬ Q ⊆ D) :
    (F.filter (fun A => A.card = 3)).card ≤
      max 10 (6 + 2*(F.filter (fun A => A.card = 6)).card) := by
  classical
  let S := F.filter (fun A => A.card = 6)
  let T := F.filter (fun A => A.card = 3)
  let Z := T.filter (fun A => A ⊆ Q)
  let L := T.filter (fun A => (A \ Q).card = 1)
  let R := T.filter (fun A => Disjoint A Q)
  have cov : T ⊆ Z ∪ L ∪ R := by
    intro A ha
    obtain ⟨haF,ha3⟩ := mem_filter.mp ha
    have hform := card_sdiff_add_card_inter A Q
    have hUform := card_union_add_card_inter A Q
    have hne : (A \ Q).card ≠ 2 := by
      intro h
      exact hQD _ (hu _ haF _ hQ) (by omega) subset_union_right
    have hbound := card_le_card (sdiff_subset : A \ Q ⊆ A)
    rcases (show (A \ Q).card = 0 ∨ (A \ Q).card = 1 ∨ (A \ Q).card = 3 by omega) with h|h|h
    · have hsub : A ⊆ Q := by simpa [sdiff_eq_empty_iff_subset] using (card_eq_zero.mp h)
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ha,hsub⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ha,h⟩))
    · have hj : (A ∩ Q).card = 0 := by omega
      exact mem_union_right _ (mem_filter.mpr ⟨ha,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hj)⟩)
  have zcap : Z.card ≤ 4 := by
    have h := card_le_card (show Z ⊆ Q.powersetCard 3 from fun A ha =>
      mem_powersetCard.mpr ⟨(mem_filter.mp ha).2,(mem_filter.mp (mem_filter.mp ha).1).2⟩)
    rwa [card_powersetCard,hQ4] at h
  have rcap : R.card ≤ 4 := by
    have h := card_le_card (show R ⊆ (U \ Q).powersetCard 3 from fun A ha => by
      obtain ⟨ht,had⟩ := mem_filter.mp ha
      obtain ⟨haf,ha3⟩ := mem_filter.mp ht
      exact mem_powersetCard.mpr ⟨fun x hx =>
        mem_sdiff.mpr ⟨hsub A haf hx,fun qx => Finset.disjoint_left.mp had hx qx⟩,ha3⟩)
    rwa [card_powersetCard,card_sdiff_of_subset (hsub Q hQ),hU,hQ4] at h
  have same (A B : Finset V) (ha : A ∈ L) (hb : B ∈ L) : A \ Q = B \ Q := by
    by_contra! hn
    obtain ⟨haT,ha1⟩ := mem_filter.mp ha
    obtain ⟨hbT,hb1⟩ := mem_filter.mp hb
    have hjoin := card_union_add_card_inter (A \ Q) (B \ Q)
    have hm : ((A \ Q) ∩ (B \ Q)).card = 0 := by
      have h := card_le_card (inter_subset_left : (A \ Q) ∩ (B \ Q) ⊆ A \ Q)
      by_contra! ht
      have eA : (A \ Q) ∩ (B \ Q) = A \ Q := eq_of_subset_of_card_le inter_subset_left (by omega)
      have eB : (A \ Q) ∩ (B \ Q) = B \ Q := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact hn (eA.symm.trans eB)
    have hDis : Disjoint Q ((A \ Q) ∪ (B \ Q)) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      rcases mem_union.mp hb with h|h <;> exact (mem_sdiff.mp h).2 ha
    let W := Q ∪ (A ∪ B)
    have hW : W = Q ∪ ((A \ Q) ∪ (B \ Q)) := by
      ext z
      simp only [W,mem_union,mem_sdiff]
      tauto
    have hW6 : W.card = 6 := by
      rw [hW,card_union_of_disjoint hDis,hQ4]
      omega
    have hWF : W ∈ F := hu _ hQ _ (hu _ (mem_filter.mp haT).1 _ (mem_filter.mp hbT).1)
    exact hQD W hWF hW6 subset_union_left
  have lcap : L.card ≤ 6 := by
    by_cases hn : L.Nonempty
    · obtain ⟨A,hA⟩ := hn
      have h := card_le_card_of_injOn (fun B => B ∩ Q) (s := L) (t := Q.powersetCard 2)
        (fun B hb => by
          have hB := mem_filter.mp hb
          have h3 := (mem_filter.mp hB.1).2
          have hh := card_sdiff_add_card_inter B Q
          exact mem_powersetCard.mpr ⟨inter_subset_right,by
            change (B ∩ Q).card = 2
            have h1 := hB.2
            omega⟩)
        (fun B hb C hc h => by
          change B ∩ Q = C ∩ Q at h
          have e := same B C hb hc
          calc
            B = (B \ Q) ∪ (B ∩ Q) := (sdiff_union_inter _ _).symm
            _ = C := by rw [e,h,sdiff_union_inter])
      rwa [card_powersetCard,hQ4] at h
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
      decide
  have comp (A B : Finset V) (ha : A ∈ Z) (hb : B ∈ R) : A ∪ B ∈ S := by
    obtain ⟨haT,haQ⟩ := mem_filter.mp ha
    obtain ⟨hbT,hbQ⟩ := mem_filter.mp hb
    obtain ⟨haF,ha3⟩ := mem_filter.mp haT
    obtain ⟨hbF,hb3⟩ := mem_filter.mp hbT
    have hdis : Disjoint A B := hbQ.symm.mono_left haQ
    exact mem_filter.mpr ⟨hu _ haF _ hbF,by rw [card_union_of_disjoint hdis,ha3,hb3]⟩
  have apart (A B : Finset V) (ha : A ∈ Z) (hb : B ∈ R) : Disjoint A B :=
    (mem_filter.mp hb).2.symm.mono_left (mem_filter.mp ha).2
  have zcap' (r : R.Nonempty) : Z.card ≤ S.card := by
    obtain ⟨B,hB⟩ := r
    apply card_le_card_of_injOn (fun A => A ∪ B)
    · exact fun A ha => comp A B ha hB
    · intro A ha C hc h
      change A ∪ B = C ∪ B at h
      have e := congrArg (fun X => X \ B) h
      simpa only [union_sdiff_cancel_right (apart A B ha hB),union_sdiff_cancel_right (apart C B hc hB)] using e
  have rcap' (z : Z.Nonempty) : R.card ≤ S.card := by
    obtain ⟨A,hA⟩ := z
    apply card_le_card_of_injOn (fun B => A ∪ B)
    · exact fun B hb => comp A B hA hb
    · intro B hb C hc h
      change A ∪ B = A ∪ C at h
      have e := congrArg (fun X => X \ A) h
      rw [union_comm A B,union_comm A C] at e
      simpa only [union_sdiff_cancel_right (apart A B hA hb).symm,
        union_sdiff_cancel_right (apart A C hA hc).symm] using e
  have h1 := card_le_card cov
  have h2 := card_union_le (Z ∪ L) R
  have h3 := card_union_le Z L
  change T.card ≤ max 10 (6 + 2*S.card)
  have a : 10 ≤ max 10 (6+2*S.card) := le_max_left ..
  have b : 6+2*S.card ≤ max 10 (6+2*S.card) := le_max_right ..
  by_cases z : Z.Nonempty
  · by_cases r : R.Nonempty
    · have hZ := zcap' r
      have hR := rcap' z
      omega
    · have hz := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp r)
      omega
  · have hz := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp z)
    omega

/-- Complete eight-point single-sextic branch, no caps on any smaller ranks. -/
theorem cardinalityWeighted_eight_at_most_one_six
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hs : (F.filter (fun A => A.card = 6)).card ≤ 1) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let S := F.filter (fun A => A.card = 6)
  change S.card ≤ 1 at hs
  by_cases h0 : S.card = 0
  · exact cardinalityWeighted_eight_no_sixes F U htop hU hsub hu hmin
      (fun A ha h => notMem_empty A (card_eq_zero.mp h0 ▸ mem_filter.mpr ⟨ha,h⟩))
  by_cases he : (F.filter (fun A => A.card = 7)).card ≤ 1
  · exact cardinalityWeighted_eight_at_most_one_seven F U htop hU hsub hu hmin he
  by_cases ht : (F.filter (fun A => A.card = 3)).card ≤ 14
  · exact cardinalityWeighted_eight_at_most_fourteen_triples F U htop hU hsub hu hmin ht
  obtain ⟨D,hD⟩ := card_eq_one.mp (show S.card = 1 by omega)
  obtain ⟨hd,hd6⟩ := mem_filter.mp (show D ∈ S from hD.symm ▸ mem_singleton_self D)
  have hS (A : Finset V) (ha : A ∈ F) (h6 : A.card = 6) : A = D :=
    mem_singleton.mp (hD ▸ (mem_filter.mpr ⟨ha,h6⟩ : A ∈ S))
  have hQ (Q : Finset V) (hq : Q ∈ F) (h4 : Q.card = 4) : Q ⊆ D := by
    by_contra! hn
    have h := eight_uncovered_quartic_triple_cap F U Q hU hsub hu hq h4
      (fun D' hd' h6 hh => hn (hS D' hd' h6 ▸ hh))
    change (F.filter (fun A => A.card = 3)).card ≤ max 10 (6 + 2*S.card) at h
    omega
  exact cardinalityWeighted_eight_one_six_all_quartics_inside F U D htop hU hd hd6 hsub hu hmin
    (by omega) hS (by omega) hQ

#print axioms eight_uncovered_quartic_triple_cap
#print axioms cardinalityWeighted_eight_at_most_one_six
end UnionClosedBoundary
