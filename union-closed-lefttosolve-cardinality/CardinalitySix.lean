import CardinalitySmall
import Mathlib.Data.Finset.Powerset

namespace UnionClosedBoundary

open Finset
variable {V : Type*} [DecidableEq V]

/-- In a six-element universe, all but two triples map to a four- or
five-element member by adjoining a fixed triple. Each fiber has size at most three. -/
theorem triple_count_bound (F : Finset (Finset V)) (U : Finset V)
    (hn : U.card = 6) (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    (F.filter (fun A => A.card = 3)).card ≤
      2 + 3 * (F.filter (fun A => A.card = 4 ∨ A.card = 5)).card := by
  classical
  let T := F.filter (fun A => A.card = 3)
  let L := F.filter (fun A => A.card = 4 ∨ A.card = 5)
  by_cases ht : T.Nonempty
  · obtain ⟨B,hB⟩ := ht
    obtain ⟨hBF,hb⟩ := mem_filter.mp hB
    let g : Finset V → Finset V := fun A => A ∪ B
    let D := T.filter (fun A => (g A).card = 4 ∨ (g A).card = 5)
    let E := T.filter (fun A => ¬ ((g A).card = 4 ∨ (g A).card = 5))
    have he : E.card ≤ 2 := by
      calc
        E.card ≤ ({B,U \ B} : Finset (Finset V)).card := by
          apply card_le_card
          intro A hA
          obtain ⟨ha,hno⟩ := mem_filter.mp hA
          obtain ⟨hAF,hac⟩ := mem_filter.mp ha
          have hAU := hsub A hAF
          have hBU := hsub B hBF
          have hlo : B.card ≤ (g A).card := card_le_card subset_union_right
          have hhi : (g A).card ≤ U.card := card_le_card (union_subset hAU hBU)
          rcases (show (g A).card = 3 ∨ (g A).card = 6 by omega) with h3 | h6
          · have ee : g A = B := (eq_of_subset_of_card_le (show B ⊆ g A from subset_union_right) (by omega)).symm
            have hs : A ⊆ B := ee ▸ subset_union_left
            exact mem_insert_self _ _ |> fun hh => (eq_of_subset_of_card_le hs (by omega)).symm ▸ hh
          · have ec := card_sdiff_add_card A B
            change (A \ B).card + B.card = (g A).card at ec
            have hs : A \ B = A := eq_of_subset_of_card_le sdiff_subset (by omega)
            have hss : A ⊆ U \ B := by
              rw [← hs]
              intro i hi
              exact mem_sdiff.mpr ⟨hAU (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
            have hc : (U \ B).card = 3 := by rw [card_sdiff_of_subset hBU,hn,hb]
            have eq := eq_of_subset_of_card_le hss (by omega)
            exact mem_insert_of_mem (mem_singleton.mpr eq)
        _ ≤ 2 := card_insert_le _ _
    have hm : Set.MapsTo g D L := by
      intro A ha
      obtain ⟨hAT,hg⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hu A (mem_filter.mp hAT).1 B hBF,hg⟩
    have hfib (C : Finset V) (hc : C ∈ L) :
        (D.filter (fun A => g A = C)).card ≤ 3 := by
      let f : Finset V → Finset V := fun A => A ∩ B
      let j : ℕ := 6 - C.card
      have inter_card (A : Finset V) (ha : A ∈ D.filter (fun A => g A = C)) : (f A).card = j := by
        obtain ⟨had,hac⟩ := mem_filter.mp ha
        have h3 := (mem_filter.mp (mem_filter.mp had).1).2
        have eq := card_union_add_card_inter A B
        change (g A).card + (f A).card = A.card + B.card at eq
        rw [hac,h3,hb] at eq
        dsimp [j]
        omega
      calc
        _ ≤ (B.powersetCard j).card := by
          apply card_le_card_of_injOn f
          · intro A ha
            exact mem_powersetCard.mpr ⟨inter_subset_right,inter_card A ha⟩
          · intro A ha A' ha' ee
            have e1 := (mem_filter.mp ha).2
            have e2 := (mem_filter.mp ha').2
            change A ∩ B = A' ∩ B at ee
            change A ∪ B = C at e1
            change A' ∪ B = C at e2
            ext x
            by_cases hx : x ∈ B
            · have hs := congrArg (fun S : Finset V => x ∈ S) ee
              simpa [mem_inter,hx] using hs
            · have hs := congrArg (fun S : Finset V => x ∈ S) (e1.trans e2.symm)
              simpa [mem_union,hx] using hs
        _ = 3 := by
          rw [card_powersetCard,hb]
          rcases (mem_filter.mp hc).2 with h4 | h5
          · simp [j,h4]
          · simp [j,h5]
    have hd : D.card ≤ 3 * L.card := by
      calc
        _ = ∑ C ∈ L, (D.filter (fun A => g A = C)).card :=
          card_eq_sum_card_fiberwise hm
        _ ≤ ∑ _ ∈ L, 3 := sum_le_sum hfib
        _ = _ := by simp [mul_comm]
    have hh : D.card + E.card = T.card := card_filter_add_card_filter_not _
    change T.card ≤ 2 + 3 * L.card
    omega
  · have he : T = ∅ := not_nonempty_iff_eq_empty.mp ht
    change T.card ≤ _
    simp [he]

#print axioms triple_count_bound

theorem cardinalityWeighted_exact_six_no_short (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hn : U.card = 6) (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let w : Finset V → ℤ := fun A => ∑ k ∈ U, contribution k A
  let lo : Finset V → ℤ := fun A => (if A = U then 36 else 0) +
    (if A.card = 0 then -6 else 0) + (if A.card = 3 then -3 else 0) +
    (if A.card = 4 ∨ A.card = 5 then 6 else 0)
  have hp (A : Finset V) (hA : A ∈ F) : lo A ≤ w A := by
    have hmax : A.card ≤ 6 := hn ▸ card_le_card (hsub A hA)
    have hs : A.card = 0 ∨ 3 ≤ A.card := by
      by_cases hne : A.Nonempty
      · exact Or.inr (hshort A hA hne)
      · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne))
    have he : A = U ↔ A.card = 6 := by
      constructor
      · rintro rfl
        exact hn
      · intro h6
        exact eq_of_subset_of_card_le (hsub A hA) (by omega)
    dsimp [lo,w]
    simp only [he,sum_contribution U A (hsub A hA),hn]
    rcases (show A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨ A.card = 6 by omega)
      with h | h | h | h | h <;> rw [h] <;> decide
  let T := F.filter (fun A => A.card = 3)
  let L := F.filter (fun A => A.card = 4 ∨ A.card = 5)
  let Z := F.filter (fun A => A.card = 0)
  have hc : T.card ≤ 2 + 3 * L.card := triple_count_bound F U hn hsub hu
  have ht : T.card ≤ 20 := by
    have hp : T ⊆ U.powersetCard 3 := by
      intro A hA
      exact mem_powersetCard.mpr ⟨hsub A (mem_filter.mp hA).1,(mem_filter.mp hA).2⟩
    have he := card_le_card hp
    rwa [card_powersetCard,hn] at he
  have hz : Z.card ≤ 1 := by
    calc
      _ ≤ ({∅} : Finset (Finset V)).card := by
        apply card_le_card
        intro A ha
        exact mem_singleton.mpr (card_eq_zero.mp (mem_filter.mp ha).2)
      _ = 1 := card_singleton _
  have one : F.filter (fun A => A = U) = {U} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact htop
  have hlo : 0 ≤ ∑ A ∈ F, lo A := by
    dsimp [lo]
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
    simp only [← sum_filter,one,sum_const,nsmul_eq_mul]
    change 0 ≤ 36 + (Z.card : ℤ) * (-6) + (T.card : ℤ) * (-3) + (L.card : ℤ) * 6
    omega
  have htotal : 0 ≤ ∑ A ∈ F, w A := hlo.trans (sum_le_sum hp)
  have hsum : 0 ≤ ∑ k ∈ U, score F k := by
    simp only [score,sum_comm (s := U) (t := F)]
    exact htotal
  have hne : U.Nonempty := card_pos.mp (by omega)
  by_contra h
  exact (not_lt_of_ge hsum) (sum_neg
    (fun k _ => lt_of_not_ge (fun hk => h ⟨k,(score_nonneg_iff F k).1 hk⟩)) hne)

#print axioms cardinalityWeighted_exact_six_no_short

/-- The cardinality-weighted union-closed conjecture on at most six elements. -/
theorem cardinalityWeighted_six (F : Finset (Finset V))
    (hne : ∃ A ∈ F, A.Nonempty)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hU : (F.biUnion id).card ≤ 6) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  by_cases h5 : (F.biUnion id).card ≤ 5
  · exact cardinalityWeighted_five F hne hu h5
  have h6 : (F.biUnion id).card = 6 := by omega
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
  apply cardinalityWeighted_exact_six_no_short F _ htop h6 hsub hu
  intro B hB hBne
  rcases (show 1 ≤ B.card from card_pos.mpr hBne) with hpos
  by_contra h
  rcases (show B.card = 1 ∨ B.card = 2 by omega) with hc | hc
  · obtain ⟨x,rfl⟩ := card_eq_one.mp hc
    exact h1 ⟨x,hB⟩
  · obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
    exact h2 ⟨x,y,hxy,hB⟩

#print axioms cardinalityWeighted_six

end UnionClosedBoundary
