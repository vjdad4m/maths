import CardinalityEightFiveTriples

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

theorem card_union_gt_of_same_card (A B : Finset V) (he : A.card = B.card) (hne : A ≠ B) :
    A.card < (A ∪ B).card := by
  by_contra h
  have eA : A = A ∪ B := eq_of_subset_of_card_le subset_union_left (by omega)
  have eB : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (by omega)
  exact hne (eA.trans eB.symm)

/-- A common five-element container makes every nonempty proper member
nonnegative after averaging over those five elements, not all eight. -/
theorem cardinalityWeighted_of_five_container (F : Finset (Finset V)) (U C : Finset V)
    (htop : U ∈ F) (hU : U.card = 8) (hC : C.card = 5) (hCU : C ⊆ U)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hc : ∀ A ∈ F, A ≠ U → A ⊆ C) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let w (A : Finset V) := ∑ k ∈ C, contribution k A
  let f (A : Finset V) : ℤ := (if A = U then 40 else 0) + (if A.card = 0 then -5 else 0)
  have hEach (A : Finset V) (hA : A ∈ F) : f A ≤ w A := by
    by_cases hAU : A = U
    · subst A
      have htopw : w U = 40 := by
        dsimp only [w]
        have hconst (k : V) (hk : k ∈ C) : contribution k U = 8 := by
          simp [contribution,hU,hCU hk]
        rw [sum_congr rfl hconst]
        simp [hC]
      have hn : U ≠ ∅ := (card_pos.mp (by omega)).ne_empty
      simp [f,hn,htopw]
    · have hsub := hc A hA hAU
      have hle : A.card ≤ 5 := hC ▸ card_le_card hsub
      have cases : A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 := by
        by_cases hn : A.Nonempty
        · have := hshort A hA hn
          omega
        · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn))
      dsimp [f,w]
      rw [sum_contribution C A hsub,hC]
      simp only [hAU,if_false,zero_add]
      rcases cases with e|e|e|e <;> rw [e] <;> decide
  let Z := F.filter (fun A => A.card = 0)
  have hZ : Z.card ≤ 1 := card_le_one.mpr (fun A hA B hB =>
    (card_eq_zero.mp (mem_filter.mp hA).2).trans (card_eq_zero.mp (mem_filter.mp hB).2).symm)
  have top : F.filter (fun A => A = U) = {U} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact htop
  have hpos : 0 ≤ ∑ A ∈ F, f A := by
    simp only [f,sum_add_distrib,← sum_filter,top,sum_const,nsmul_eq_mul]
    change 0 ≤ (1 : ℤ) * 40 + (Z.card : ℤ) * (-5)
    omega
  have total : 0 ≤ ∑ k ∈ C, score F k := by
    simp only [score,sum_comm (s := C) (t := F)]
    exact hpos.trans (sum_le_sum hEach)
  by_contra hn
  exact (not_lt_of_ge total) (sum_neg
    (fun k _ => lt_of_not_ge (fun hk => hn ⟨k,(score_nonneg_iff F k).1 hk⟩))
    (card_pos.mp (by omega)))

/-- On eight elements, at least six triples and no six- or seven-set force
concentration in a five-set. -/
theorem cardinalityWeighted_eight_six_triples_no_large
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hT : 6 ≤ (F.filter (fun A => A.card = 3)).card)
    (hno : ∀ A ∈ F, A.card ≠ 6 ∧ A.card ≠ 7) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let T := F.filter (fun A => A.card = 3)
  have hT' : 6 ≤ T.card := hT
  have nofit (K : Finset V) (hK : K.card ≤ 4) (ht : ∀ A ∈ T, A ⊆ K) : False := by
    have hle : T.card ≤ (K.powersetCard 3).card := card_le_card (fun A hA =>
      mem_powersetCard.mpr ⟨ht A hA,(mem_filter.mp hA).2⟩)
    rw [card_powersetCard] at hle
    have hh : K.card.choose 3 ≤ 4 := (Nat.choose_le_choose 3 hK).trans (by decide)
    omega
  have either (A : Finset V) (ha : A ∈ T) (B : Finset V) (hb : B ∈ F) (hB : B.card = 5) :
      A ⊆ B ∨ A = U \ B := by
    have hf := hu A (mem_filter.mp ha).1 B hb
    have hz := hsub _ hf
    have huC := card_le_card hz
    have hmin := card_le_card (subset_union_right (s₁ := A) (s₂ := B))
    have h3 := (mem_filter.mp ha).2
    obtain ⟨h6,h7⟩ := hno _ hf
    by_cases hs : (A ∪ B).card = 5
    · exact Or.inl ((eq_of_subset_of_card_le subset_union_right (by omega) :
        B = A ∪ B).symm ▸ subset_union_left)
    · have hj : A ∪ B = U := eq_of_subset_of_card_le hz (by omega)
      have hi := card_union_add_card_inter A B
      rw [hj,hU,h3,hB] at hi
      have he : A ∩ B = ∅ := card_eq_zero.mp (by omega)
      right
      ext x
      rw [mem_sdiff,← hj,mem_union]
      constructor
      · intro hx
        refine ⟨Or.inl hx,fun hb => ?_⟩
        have hx' : x ∈ A ∩ B := mem_inter.mpr ⟨hx,hb⟩
        simp [he] at hx'
      · rintro ⟨hx,hxb⟩
        exact hx.resolve_right hxb
  have inB (B : Finset V) (hb : B ∈ F) (hb5 : B.card = 5) (A : Finset V) (ha : A ∈ T) :
      A ⊆ B := by
    rcases either A ha B hb hb5 with h|h
    · exact h
    · exfalso
      have pos : 0 < (T.erase A).card := by rw [card_erase_of_mem ha]; omega
      obtain ⟨X,hX⟩ := card_pos.mp pos
      obtain ⟨hne,hxt⟩ := mem_erase.mp hX
      have hxB := (either X hxt B hb hb5).resolve_right (fun e => hne (e.trans h.symm))
      have hd : Disjoint A X := by
        rw [h]
        exact disjoint_left.mpr (fun x hx hxx => (mem_sdiff.mp hx).2 (hxB hxx))
      have h6 : (A ∪ X).card = 6 := by
        rw [card_union_of_disjoint hd,(mem_filter.mp ha).2,(mem_filter.mp hxt).2]
      exact (hno _ (hu A (mem_filter.mp ha).1 X (mem_filter.mp hxt).1)).1 h6
  by_cases Bex : ∃ B ∈ F, B.card = 5
  · obtain ⟨B,hBF,hB5⟩ := Bex
    have eqB (C : Finset V) (hC : C ∈ F) (hC5 : C.card = 5) : C = B := by
      by_contra hne
      have hf := hu C hC B hBF
      have huL := card_union_gt_of_same_card C B (hC5.trans hB5.symm) hne
      have cU := card_le_card (hsub _ hf)
      obtain ⟨h6,h7⟩ := hno _ hf
      have hi := card_union_add_card_inter C B
      exact nofit (C ∩ B) (by omega) (fun A ha =>
        subset_inter (inB C hC hC5 A ha) (inB B hBF hB5 A ha))
    have all (A : Finset V) (ha : A ∈ F) (hne : A ≠ U) : A ⊆ B := by
      have hle := card_le_card (hsub A ha)
      have h8 : A.card ≠ 8 := fun e => hne (eq_of_subset_of_card_le (hsub A ha) (by omega))
      obtain ⟨h6,h7⟩ := hno A ha
      by_cases hnon : A.Nonempty
      · have h3 := hshort A ha hnon
        rcases (show A.card = 3 ∨ A.card = 4 ∨ A.card = 5 by omega) with j|j|j
        · exact inB B hBF hB5 A (mem_filter.mpr ⟨ha,j⟩)
        · by_contra hAB
          apply nofit A (by omega)
          intro X hX
          have hx3 := (mem_filter.mp hX).2
          have hJ := hu A ha X (mem_filter.mp hX).1
          have hcap : (A ∪ X).card ≤ 7 := by
            have hh := card_union_add_card_inter A X
            omega
          have hl := card_le_card (subset_union_left (s₁ := A) (s₂ := X))
          obtain ⟨hj6,hj7⟩ := hno _ hJ
          by_cases hj : (A ∪ X).card = 5
          · exact (hAB (eqB _ hJ hj ▸ subset_union_left)).elim
          · have hEq : A = A ∪ X := eq_of_subset_of_card_le subset_union_left (by omega)
            exact hEq.symm ▸ subset_union_right
        · exact eqB A ha j ▸ Subset.rfl
      · rw [not_nonempty_iff_eq_empty.mp hnon]
        exact empty_subset _
    exact cardinalityWeighted_of_five_container F U B htop hU hB5 (hsub B hBF) hshort all
  · exfalso
    obtain ⟨A,hA⟩ := card_pos.mp (show 0 < T.card by omega)
    have hp : 0 < (T.erase A).card := by rw [card_erase_of_mem hA]; omega
    obtain ⟨B,hB⟩ := card_pos.mp hp
    obtain ⟨hne,hBt⟩ := mem_erase.mp hB
    have ha3 := (mem_filter.mp hA).2
    have hb3 := (mem_filter.mp hBt).2
    let K := A ∪ B
    have hKF : K ∈ F := hu A (mem_filter.mp hA).1 B (mem_filter.mp hBt).1
    have hK4 : K.card = 4 := by
      have hl := card_union_gt_of_same_card A B (ha3.trans hb3.symm) hne.symm
      have hh := card_union_add_card_inter A B
      have h5 : K.card ≠ 5 := fun h => Bex ⟨K,hKF,h⟩
      have h6 := (hno K hKF).1
      change A.card < K.card at hl
      change K.card + _ = _ at hh
      omega
    apply nofit K (by omega)
    intro X hx
    have hf := hu K hKF X (mem_filter.mp hx).1
    have hx3 := (mem_filter.mp hx).2
    have h5 : (K ∪ X).card ≠ 5 := fun h => Bex ⟨_,hf,h⟩
    obtain ⟨h6,h7⟩ := hno _ hf
    have hh := card_union_add_card_inter K X
    have eq : K = K ∪ X := eq_of_subset_of_card_le subset_union_left (by omega)
    exact eq.symm ▸ subset_union_right

#print axioms cardinalityWeighted_of_five_container
#print axioms cardinalityWeighted_eight_six_triples_no_large

end UnionClosedBoundary
