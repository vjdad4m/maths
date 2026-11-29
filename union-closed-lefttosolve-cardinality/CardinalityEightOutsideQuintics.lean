import CardinalityEightOutsideQuartics

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- If the only allowed ranks of a proper member through the outside point
are three through five, two distinct outside quintics rule out every
outside triple and all but one outside quartic. The seven-point theorem
therefore transfers to the entire family. -/
theorem cardinalityWeighted_eight_two_outside_quintics
    (F : Finset (Finset V)) (U C : Finset V) (x : V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hcF : C ∈ F) (hc : C.card = 7)
    (hxU : x ∈ U) (hxC : x ∉ C)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hout : ∀ A ∈ F, x ∈ A → A ≠ U → 3 ≤ A.card ∧ A.card ≤ 5)
    (hcounts : 2 ≤ (F.filter (fun A => x ∈ A ∧ A.card = 5)).card) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let P := F.filter (fun A => x ∈ A ∧ A.card = 5)
  have hP : 2 ≤ P.card := hcounts
  obtain ⟨D,hD,E,hE,hDE⟩ : ∃ D ∈ P, ∃ E ∈ P, D ≠ E :=
    one_lt_card.mp (by omega)
  have unions (A B : Finset V) (hA : A ∈ F) (hB : B ∈ F)
      (hxA : x ∈ A) : A ∪ B = U ∨ (A ∪ B).card ≤ 5 := by
    by_cases h : A ∪ B = U
    · exact Or.inl h
    · exact Or.inr (hout _ (hu A hA B hB) (mem_union_left _ hxA) h).2
  have maxunion (A B : Finset V) (hA : A ∈ P) (hB : B ∈ P)
      (hne : A ≠ B) : A ∪ B = U := by
    obtain ⟨haf,hax,ha⟩ := mem_filter.mp hA
    obtain ⟨hbf,_,hb⟩ := mem_filter.mp hB
    rcases unions A B haf hbf hax with h | h
    · exact h
    · exact (hne ((eq_of_subset_of_card_le subset_union_left (by omega : (A ∪ B).card ≤ A.card)).trans
        (eq_of_subset_of_card_le subset_union_right (by omega : (A ∪ B).card ≤ B.card)).symm)).elim
  have withFive (A B : Finset V) (hA : A ∈ F) (hB : B ∈ P)
      (hxA : x ∈ A) : A ∪ B = U ∨ A ⊆ B := by
    obtain ⟨hbf,_,hb⟩ := mem_filter.mp hB
    rcases unions A B hA hbf hxA with h | h
    · exact Or.inl h
    · have he : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (by omega)
      exact Or.inr (he ▸ subset_union_left)
  have interLe (A B : Finset V) (hxA : x ∈ A) (hxB : x ∈ B) :
      (A ∪ B).card + 1 ≤ A.card + B.card := by
    have hp : 1 ≤ (A ∩ B).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨hxA,hxB⟩⟩
    have hi := card_union_add_card_inter A B
    omega
  have rank (A : Finset V) (hA : A ∈ F) (hxA : x ∈ A) (hne : A ≠ U) :
      A.card = 4 ∨ A.card = 5 := by
    obtain ⟨hl,hh⟩ := hout A hA hxA hne
    by_contra hn
    have h3 : A.card = 3 := by omega
    obtain ⟨_,hdx,hd5⟩ := mem_filter.mp hD
    obtain ⟨_,hex,he5⟩ := mem_filter.mp hE
    have lD := interLe A D hxA hdx
    have lE := interLe A E hxA hex
    have hAD : A ⊆ D := (withFive A D hA hD hxA).resolve_left (fun h => by rw [h,hU] at lD; omega)
    have hAE : A ⊆ E := (withFive A E hA hE hxA).resolve_left (fun h => by rw [h,hU] at lE; omega)
    have hle : A.card ≤ (D ∩ E).card := card_le_card (subset_inter hAD hAE)
    have hde := card_union_add_card_inter D E
    rw [maxunion D E hD hE hDE,hU,hd5,he5] at hde
    omega
  let Q := F.filter (fun A => x ∈ A ∧ A.card = 4)
  have hQ : Q.card ≤ 1 := by
    apply card_le_one.mpr
    intro A hA B hB
    by_contra hne
    obtain ⟨haf,hax,ha4⟩ := mem_filter.mp hA
    obtain ⟨hbf,hbx,hb4⟩ := mem_filter.mp hB
    let T := A ∪ B
    have hl : A.card < T.card := by
      apply lt_of_le_of_ne (card_le_card subset_union_left)
      intro h
      change A.card = T.card at h
      have hEqA : A = T := eq_of_subset_of_card_le subset_union_left (by omega)
      have hEqB : B = T := eq_of_subset_of_card_le subset_union_right (by omega)
      exact hne (hEqA.trans hEqB.symm)
    have hle := interLe A B hax hbx
    change T.card + 1 ≤ A.card + B.card at hle
    have hTU : T ≠ U := fun h => by rw [h,hU] at hle; omega
    have hTf := hu A haf B hbf
    have hxT : x ∈ T := mem_union_left _ hax
    have hT5 : T.card = 5 := by have ht := hout T hTf hxT hTU; omega
    have hTP : T ∈ P := mem_filter.mpr ⟨hTf,hxT,hT5⟩
    have hother : ∃ W ∈ P, T ≠ W := by
      by_cases h : T = D
      · exact ⟨E,hE,h.trans_ne hDE⟩
      · exact ⟨D,hD,h⟩
    obtain ⟨W,hW,hTW⟩ := hother
    obtain ⟨_,hwx,hw5⟩ := mem_filter.mp hW
    have hiTW := card_union_add_card_inter T W
    rw [maxunion T W hTP hW hTW,hU,hT5,hw5] at hiTW
    have hAW : A ∪ W = U := by
      rcases withFive A W haf hW hax with h | h
      · exact h
      · have hle' := card_le_card (subset_inter (subset_union_left : A ⊆ T) h)
        change A.card ≤ (T ∩ W).card at hle'
        omega
    have hBW : B ∪ W = U := by
      rcases withFive B W hbf hW hbx with h | h
      · exact h
      · have hle' := card_le_card (subset_inter (subset_union_right : B ⊆ T) h)
        change B.card ≤ (T ∩ W).card at hle'
        omega
    have hiAW := card_union_add_card_inter A W
    have hiBW := card_union_add_card_inter B W
    rw [hAW,hU,ha4,hw5] at hiAW
    rw [hBW,hU,hb4,hw5] at hiBW
    have hAeq : ({x} : Finset V) = A ∩ W :=
      eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hax,hwx⟩)) (by simp; omega)
    have hBeq : ({x} : Finset V) = B ∩ W :=
      eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hbx,hwx⟩)) (by simp; omega)
    have hTw : T ∩ W = {x} := by
      ext y
      simp only [T,mem_inter,mem_union]
      constructor
      · rintro ⟨ha | hb,hw⟩
        · rw [hAeq]
          exact mem_inter.mpr ⟨ha,hw⟩
        · rw [hBeq]
          exact mem_inter.mpr ⟨hb,hw⟩
      · rw [hAeq]
        intro hm
        exact ⟨Or.inl (mem_inter.mp hm).1,(mem_inter.mp hm).2⟩
    rw [hTw,card_singleton] at hiTW
    omega
  exact cardinalityWeighted_eight_outside_quartics_outnumbered F U C x
    htop hU hcF hc hxU hxC hsub hu rank (lt_of_le_of_lt hQ (by omega : 1 < P.card))

#print axioms cardinalityWeighted_eight_two_outside_quintics
end UnionClosedBoundary
