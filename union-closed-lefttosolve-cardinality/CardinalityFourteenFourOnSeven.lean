import CardinalitySevenFourOnSix
import CardinalityRegularFourteenLocal

namespace UnionClosedBoundary
open Finset

private theorem card_sdiff_sub {α : Type*} [DecidableEq α] {A B : Finset α} (h : A ⊆ B) :
    (B \ A).card = B.card - A.card := by
  have := card_sdiff_add_card_eq_card h; omega

private theorem nat_smul_eq_mul (n m : ℕ) : n • m = n * m := by simp
variable {V : Type*} [DecidableEq V]

/-- Double-counting dichotomy for 14 four-subsets of a seven-point set T:
either deleting some point x ∈ T leaves at least 7 four-subsets on T.erase x,
or every point of T occurs in exactly 8 of the 14 sets. -/
private theorem fourteen_on_seven_dichotomy
    (T : Finset V) (seven : T.card = 7) (S : Finset (Finset V))
    (sub : S ⊆ T.powersetCard 4) (card14 : S.card = 14) :
    (∃ x ∈ T, 7 ≤ (S.filter (fun A => x ∉ A)).card) ∨
    (∃ e : Fin 7 ↪ V, ∃ Q : Finset (Finset (Fin 7)),
      ((univ : Finset (Fin 7)).map e) = T ∧
      Reg14Seeds Q ∧
      ∀ A ∈ Q, A.map e ∈ S) := by
  classical
  by_cases h7 : ∃ x ∈ T, 7 ≤ (S.filter (fun A => x ∉ A)).card
  · exact Or.inl h7
  · right
    have hle6 : ∀ x ∈ T, (S.filter (fun A => x ∉ A)).card ≤ 6 := fun x hx => by
      by_contra! hgt
      exact h7 ⟨x, hx, hgt⟩
    have hsum : ∑ x ∈ T, (S.filter (fun A => x ∉ A)).card = 42 := by
      have h1 : ∑ x ∈ T, (S.filter (fun A => x ∉ A)).card = ∑ A ∈ S, (T \ A).card := by
        simp only [card_eq_sum_ones, sum_filter]
        rw [sum_comm]
        apply sum_congr rfl; intro A _
        rw [← sum_filter, show T.filter (fun x => x ∉ A) = T \ A from by ext x; simp [mem_sdiff]]
      have h2 : ∑ A ∈ S, (T \ A).card = ∑ _A ∈ S, 3 := by
        apply sum_congr rfl; intro A hA
        obtain ⟨hAT, hA4⟩ := mem_powersetCard.mp (sub hA)
        rw [card_sdiff_sub hAT, seven, hA4]
      rw [h1, h2, sum_const, nat_smul_eq_mul, card14]
    have heq6 : ∀ x ∈ T, (S.filter (fun A => x ∉ A)).card = 6 := by
      intro x hx
      by_contra hne
      have hlt : (S.filter (fun A => x ∉ A)).card < 6 := by have := hle6 x hx; omega
      have hsum_lt : ∑ y ∈ T, (S.filter (fun A => y ∉ A)).card < ∑ _y ∈ T, 6 :=
        sum_lt_sum (fun y hy => hle6 y hy) ⟨x, hx, hlt⟩
      rw [sum_const, nat_smul_eq_mul, seven] at hsum_lt
      omega
    have heq8 : ∀ x ∈ T, (S.filter (fun A => x ∈ A)).card = 8 := by
      intro x hx
      have hadd : (S.filter (fun A => x ∈ A)).card + (S.filter (fun A => x ∉ A)).card = S.card := by
        rw [← card_union_of_disjoint]
        · congr 1; ext A; simp only [mem_union, mem_filter]; tauto
        · exact disjoint_left.mpr (fun A h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2)
      have := heq6 x hx
      omega
    let f : Fin 7 ≃ ↥T := Fintype.equivOfCardEq (by simpa using seven.symm)
    let e : Fin 7 ↪ V := ⟨fun i => (f i).val, fun i j h => f.injective (Subtype.ext h)⟩
    have top : ((univ : Finset (Fin 7)).map e) = T := by
      ext x
      constructor
      · intro m; obtain ⟨i, _, rfl⟩ := mem_map.mp m; exact (f i).property
      · intro xT
        exact mem_map.mpr ⟨f.symm ⟨x, xT⟩, mem_univ _, congrArg Subtype.val (f.apply_symm_apply ⟨x, xT⟩)⟩
    let Q := ((univ : Finset (Fin 7)).powersetCard 4).filter (fun A => A.map e ∈ S)
    have hQimg : Q.image (fun A => A.map e) = S := by
      ext X
      constructor
      · intro hX
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
        exact (mem_filter.mp hA).2
      · intro hXS
        obtain ⟨hXT, hX4⟩ := mem_powersetCard.mp (sub hXS)
        have hXm : X ⊆ (univ : Finset (Fin 7)).map e := top.symm ▸ hXT
        obtain ⟨A, _, hAe⟩ := preimage_subset_of_map e univ X hXm
        have hA4 : A.card = 4 := by rw [← card_map e, hAe]; exact hX4
        exact mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hA4⟩, hAe.symm ▸ hXS⟩, hAe⟩
    have hQ : Reg14Seeds Q := by
      refine ⟨filter_subset _ _, ?_, ?_⟩
      · rw [← card_image_of_injective Q (map_injective e), hQimg, card14]
      · intro i
        have hfilt : (Q.filter (fun A => i ∈ A)).image (fun A => A.map e) = S.filter (fun X => e i ∈ X) := by
          ext X
          simp only [mem_image, mem_filter]
          constructor
          · rintro ⟨A, ⟨hAQ, hiA⟩, rfl⟩
            exact ⟨(mem_filter.mp hAQ).2, mem_map.mpr ⟨i, hiA, rfl⟩⟩
          · rintro ⟨hXS, heiX⟩
            rw [← hQimg] at hXS
            obtain ⟨A, hAQ, rfl⟩ := mem_image.mp hXS
            have hiA : i ∈ A := by
              obtain ⟨j, hjA, hje⟩ := mem_map.mp heiX
              exact (e.injective hje) ▸ hjA
            exact ⟨A, ⟨hAQ, hiA⟩, rfl⟩
        rw [← card_image_of_injective (Q.filter (fun A => i ∈ A)) (map_injective e), hfilt]
        exact heq8 (e i) (top ▸ mem_map.mpr ⟨i, mem_univ _, rfl⟩)
    exact ⟨e, Q, top, hQ, fun A hA => (mem_filter.mp hA).2⟩

/-- Fourteen distinct four-element members on a seven-point support
always force a cardinality-weighted witness on those seven points,
irrespective of any exterior points in the ambient union-closed family. -/
theorem cardinalityWeighted_fourteen_four_members_on_seven
    (F : Finset (Finset V)) (T : Finset V) (seven : T.card = 7)
    (cl : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (dense : 14 ≤ ((T.powersetCard 4).filter (· ∈ F)).card) :
    ∃ x ∈ T, 0 ≤ score F x := by
  classical
  obtain ⟨S, sub, card14⟩ := exists_subset_card_eq dense
  rcases fourteen_on_seven_dichotomy T seven S (sub.trans (filter_subset _ _)) card14 with
    ⟨x, hxT, h7⟩ | ⟨e, Q, top, hQ, hQS⟩
  · let T' := T.erase x
    have six : T'.card = 6 := by rw [card_erase_of_mem hxT, seven]
    have hsub' : S.filter (fun A => x ∉ A) ⊆ (T'.powersetCard 4).filter (· ∈ F) := by
      intro A hA
      obtain ⟨hAS, hxA⟩ := mem_filter.mp hA
      obtain ⟨hAT4, hAF⟩ := mem_filter.mp (sub hAS)
      obtain ⟨hAT, hA4⟩ := mem_powersetCard.mp hAT4
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, hA4⟩, hAF⟩
      intro y hy
      exact mem_erase.mpr ⟨fun h => hxA (h ▸ hy), hAT hy⟩
    have dense' : 7 ≤ ((T'.powersetCard 4).filter (· ∈ F)).card := h7.trans (card_le_card hsub')
    obtain ⟨y, hyT', hyScore⟩ := cardinalityWeighted_seven_four_members_on_six F T' six cl dense'
    exact ⟨y, erase_subset x T hyT', hyScore⟩
  · rw [← top]
    exact weighted_witness_from_forced_local_sets F e Q (fun _ => 1) 0 (by decide) cl
      (fun A hA => (mem_filter.mp (sub (hQS A hA))).2)
      (fun J hJcl hJst => regular_fourteen_on_seven_local_law Q hQ J hJcl hJst)

/-- The same fourteen-on-seven forcing theorem with arbitrary, possibly unequal
indivisible tied coordinate blocks. -/
theorem cardinalityWeighted_fourteen_four_tied_members_on_seven
    (F : Finset (Finset V)) (T : Finset V) (seven : T.card = 7)
    (B : V → Finset V) (rep : ∀ x ∈ T, x ∈ B x) (dis : (↑T : Set V).PairwiseDisjoint B)
    (cl : ∀ A ∈ F, ∀ C ∈ F, A ∪ C ∈ F)
    (tied : ∀ A ∈ F, ∀ x ∈ T, (x ∈ A → B x ⊆ A) ∧ (x ∉ A → Disjoint A (B x)))
    (dense : 14 ≤ ((T.powersetCard 4).filter (fun A => A.biUnion B ∈ F)).card) :
    ∃ x ∈ T, 0 ≤ score F x := by
  classical
  obtain ⟨S, sub, card14⟩ := exists_subset_card_eq dense
  rcases fourteen_on_seven_dichotomy T seven S (sub.trans (filter_subset _ _)) card14 with
    ⟨x, hxT, h7⟩ | ⟨e, Q, top, hQ, hQS⟩
  · let T' := T.erase x
    have six : T'.card = 6 := by rw [card_erase_of_mem hxT, seven]
    have hsub' : S.filter (fun A => x ∉ A) ⊆ (T'.powersetCard 4).filter (fun A => A.biUnion B ∈ F) := by
      intro A hA
      obtain ⟨hAS, hxA⟩ := mem_filter.mp hA
      obtain ⟨hAT4, hAF⟩ := mem_filter.mp (sub hAS)
      obtain ⟨hAT, hA4⟩ := mem_powersetCard.mp hAT4
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, hA4⟩, hAF⟩
      intro y hy
      exact mem_erase.mpr ⟨fun h => hxA (h ▸ hy), hAT hy⟩
    have dense' : 7 ≤ ((T'.powersetCard 4).filter (fun A => A.biUnion B ∈ F)).card :=
      h7.trans (card_le_card hsub')
    have hT'sub : (↑T' : Set V) ⊆ (↑T : Set V) := fun y hy => erase_subset x T hy
    obtain ⟨y, hyT', hyScore⟩ := cardinalityWeighted_seven_four_tied_members_on_six F T' six B
      (fun y hy => rep y (erase_subset x T hy)) (dis.subset hT'sub) cl
      (fun A hA y hy => tied A hA y (erase_subset x T hy)) dense'
    exact ⟨y, erase_subset x T hyT', hyScore⟩
  · have on (i : Fin 7) : e i ∈ T := top ▸ mem_map.mpr ⟨i, mem_univ _, rfl⟩
    have forced (A : Finset (Fin 7)) (hA : A ∈ Q) : A.biUnion (fun i => B (e i)) ∈ F := by
      rw [← biUnion_map_block]
      exact (mem_filter.mp (sub (hQS A hA))).2
    have dd : (Set.univ : Set (Fin 7)).PairwiseDisjoint (fun i => B (e i)) :=
      fun i _ j _ ne => dis (on i) (on j) (fun h => ne (e.injective h))
    obtain ⟨i, ok⟩ := weighted_witness_from_forced_tied_blocks F (fun i => B (e i)) e
      (fun i => rep (e i) (on i)) dd Q (fun _ => 1) 0 (by decide) cl
      (fun A a i => tied A a (e i) (on i)) forced
      (fun J hJcl hJst => regular_fourteen_on_seven_local_law Q hQ J hJcl hJst)
    exact ⟨e i, on i, ok⟩

#print axioms cardinalityWeighted_fourteen_four_members_on_seven
#print axioms cardinalityWeighted_fourteen_four_tied_members_on_seven
end UnionClosedBoundary
