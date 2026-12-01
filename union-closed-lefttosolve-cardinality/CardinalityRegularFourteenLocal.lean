import CardinalityRegularFourteenCases0
import CardinalityRegularFourteenCases1
import CardinalityRegularFourteenKK
import CardinalityWeightedModuleTrace

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem card_sdiff_sub {α : Type*} [DecidableEq α] {A B : Finset α} (h : A ⊆ B) :
    (B \ A).card = B.card - A.card := by
  have := card_sdiff_add_card_eq_card h; omega

private theorem nat_smul_eq_mul (n m : ℕ) : n • m = n * m := by simp

def Reg14Seeds (Q : Finset (Finset (Fin 7))) : Prop :=
  Q ⊆ (univ : Finset (Fin 7)).powersetCard 4 ∧
  Q.card = 14 ∧
  ∀ x : Fin 7, (Q.filter (fun C => x ∈ C)).card = 8

private theorem reg14_avoid_six (Q : Finset (Finset (Fin 7))) (hQ : Reg14Seeds Q) (x : Fin 7) :
    (Q.filter (fun C => x ∉ C)).card = 6 := by
  have hadd : (Q.filter (fun C => x ∈ C)).card + (Q.filter (fun C => x ∉ C)).card = Q.card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext C; simp only [mem_union, mem_filter]; tauto
    · exact disjoint_left.mpr (fun C h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2)
  have h8 := hQ.2.2 x
  have h14 := hQ.2.1
  omega

private theorem reg14_pair_common (Q : Finset (Finset (Fin 7))) (hQ : Reg14Seeds Q) (x y : Fin 7) :
    2 ≤ (Q.filter (fun C => x ∈ C ∧ y ∈ C)).card := by
  have h1 := hQ.2.2 x
  have h2 := hQ.2.2 y
  have hunion : ((Q.filter (fun C => x ∈ C)) ∪ (Q.filter (fun C => y ∈ C))).card ≤ Q.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hinter : (Q.filter (fun C => x ∈ C)) ∩ (Q.filter (fun C => y ∈ C)) =
      Q.filter (fun C => x ∈ C ∧ y ∈ C) := by
    ext C; simp only [mem_inter, mem_filter]; tauto
  have hinc := card_union_add_card_inter (Q.filter (fun C => x ∈ C)) (Q.filter (fun C => y ∈ C))
  rw [h1, h2, hinter] at hinc
  have h14 := hQ.2.1
  omega

private theorem reg14_erase_in_gen (Q : Finset (Finset (Fin 7))) (hQ : Reg14Seeds Q) (x : Fin 7) :
    (univ : Finset (Fin 7)).erase x ∈ generatedFamily Q := by
  classical
  let Qx := Q.filter (fun C => x ∉ C)
  have hQx_card : Qx.card = 6 := reg14_avoid_six Q hQ x
  let U := Qx.biUnion id
  have hU_sub : U ⊆ (univ : Finset (Fin 7)).erase x := by
    intro y hy
    obtain ⟨C, hC, hyC⟩ := mem_biUnion.mp hy
    refine mem_erase.mpr ⟨fun h => (mem_filter.mp hC).2 (h ▸ hyC), mem_univ _⟩
  have hU_eq : U = (univ : Finset (Fin 7)).erase x := by
    apply eq_of_subset_of_card_le hU_sub
    by_contra! hlt
    have hU5 : U.card ≤ 5 := by
      have h6 : ((univ : Finset (Fin 7)).erase x).card = 6 := by simp
      omega
    have hQx_sub : Qx ⊆ U.powersetCard 4 := by
      intro C hC
      refine mem_powersetCard.mpr ⟨fun y hy => mem_biUnion.mpr ⟨C, hC, hy⟩,
        (mem_powersetCard.mp (hQ.1 (mem_filter.mp hC).1)).2⟩
    have hle : Qx.card ≤ U.card.choose 4 := by
      rw [← card_powersetCard]; exact card_le_card hQx_sub
    have hch : U.card.choose 4 ≤ 5 := by
      have hcases : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 ∨ U.card = 3 ∨ U.card = 4 ∨ U.card = 5 := by omega
      rcases hcases with h|h|h|h|h|h <;> rw [h] <;> decide
    omega
  rw [← hU_eq]
  exact mem_generatedFamily.mpr ⟨Qx, filter_subset _ _, rfl⟩

private theorem reg14_promote_six (Q J : Finset (Finset (Fin 7))) (hQ : Reg14Seeds Q)
    (hJst : ∀ A ∈ J, ∀ C ∈ Q, A ∪ C ∈ J)
    (A : Finset (Fin 7)) (hA : A ∈ J) (B : Finset (Fin 7)) (hAB : A ⊆ B) (hB6 : 6 ≤ B.card) :
    B ∈ J := by
  have hBgen : B ∈ generatedFamily Q := by
    have hB7 : B.card ≤ 7 := by simpa using card_le_card (subset_univ B)
    have hcases : B.card = 6 ∨ B.card = 7 := by omega
    rcases hcases with h6 | h7
    · have hc1 : ((univ : Finset (Fin 7)) \ B).card = 1 := by
        rw [card_sdiff_sub (subset_univ B), card_univ, Fintype.card_fin, h6]
      obtain ⟨x, hx⟩ := card_eq_one.mp hc1
      have hBeq : B = (univ : Finset (Fin 7)).erase x := by
        ext y
        have hy : y ∈ univ \ B ↔ y = x := by rw [hx, mem_singleton]
        simp only [mem_sdiff, mem_univ, true_and] at hy
        simp only [mem_erase, mem_univ, and_true]
        tauto
      rw [hBeq]; exact reg14_erase_in_gen Q hQ x
    · have hBeq : B = univ := eq_of_subset_of_card_le (subset_univ B) (by simp [h7])
      rw [hBeq]
      have h0 := reg14_erase_in_gen Q hQ 0
      have h1 := reg14_erase_in_gen Q hQ 1
      obtain ⟨S0, hS0, heq0⟩ := mem_generatedFamily.mp h0
      obtain ⟨S1, hS1, heq1⟩ := mem_generatedFamily.mp h1
      refine mem_generatedFamily.mpr ⟨S0 ∪ S1, union_subset hS0 hS1, ?_⟩
      rw [union_biUnion, heq0, heq1]
      ext z; simp only [mem_union, mem_erase, mem_univ, and_true, iff_true]
      by_cases hz : z = 0
      · right; subst hz; decide
      · left; exact hz
  have h := stable_trace_generated J Q hJst A hA B hBgen
  rwa [union_eq_right.mpr hAB] at h

private theorem score_card_formula_ord (A : Finset (Fin 7)) :
    maskWeightedOrdinary (fun _ => 1) A = 2 * (A.card : ℤ) - 7 := by
  have h := reg14OrdScore_eq (encodeSubset7 A) (mem_range.mpr (by
    have h1 : encodeSubset7 A ≤ encodeSubset7 univ := sum_le_sum_of_subset (subset_univ _)
    have h2 : encodeSubset7 (univ : Finset (Fin 7)) = 127 := by decide
    omega))
  rw [decodeSubset_encodeSubset7] at h
  rw [← h]; unfold reg14OrdScore
  rw [pop7_eq_card _ (mem_range.mpr (by
    have h1 : encodeSubset7 A ≤ encodeSubset7 univ := sum_le_sum_of_subset (subset_univ _)
    have h2 : encodeSubset7 (univ : Finset (Fin 7)) = 127 := by decide
    omega)), decodeSubset_encodeSubset7]

private theorem score_card_formula_int (A : Finset (Fin 7)) :
    maskWeightedIntrinsic (fun _ => 1) A = 2 * (A.card : ℤ) * (A.card : ℤ) - 6 * (A.card : ℤ) - 7 := by
  have h := reg14IntScore_eq (encodeSubset7 A) (mem_range.mpr (by
    have h1 : encodeSubset7 A ≤ encodeSubset7 univ := sum_le_sum_of_subset (subset_univ _)
    have h2 : encodeSubset7 (univ : Finset (Fin 7)) = 127 := by decide
    omega))
  rw [decodeSubset_encodeSubset7] at h
  rw [← h]; unfold reg14IntScore
  rw [pop7_eq_card _ (mem_range.mpr (by
    have h1 : encodeSubset7 A ≤ encodeSubset7 univ := sum_le_sum_of_subset (subset_univ _)
    have h2 : encodeSubset7 (univ : Finset (Fin 7)) = 127 := by decide
    omega)), decodeSubset_encodeSubset7]

/-- Case where all sets in nonempty J share a common element. -/
private theorem reg14_nonempty_inter_law (Q J : Finset (Finset (Fin 7)))
    (hQ : Reg14Seeds Q) (hJst : ∀ A ∈ J, ∀ C ∈ Q, A ∪ C ∈ J)
    (hJne : J.Nonempty) (hCommon : ∃ x₀ : Fin 7, ∀ A ∈ J, x₀ ∈ A) :
    (0 ≤ ∑ A ∈ J, maskWeightedIntrinsic (fun _ => 1) A) ∧
    (0 ≤ ∑ A ∈ J, maskWeightedOrdinary (fun _ => 1) A) := by
  classical
  let K := (univ : Finset (Fin 7)).filter (fun x => ∀ A ∈ J, x ∈ A)
  have hKpos : 1 ≤ K.card := by
    obtain ⟨x₀, hx₀⟩ := hCommon
    exact card_pos.mpr ⟨x₀, mem_filter.mpr ⟨mem_univ _, hx₀⟩⟩
  have hKsub (A : Finset (Fin 7)) (hA : A ∈ J) : K ⊆ A :=
    fun x hx => (mem_filter.mp hx).2 A hA
  let c (r : ℕ) : ℕ := (J.filter (fun A => A.card = r)).card
  have hsum (f : ℕ → ℤ) : (∑ A ∈ J, f A.card) = ∑ r ∈ range 8, (c r : ℤ) * f r := by
    have hto : ∀ A ∈ J, A.card ∈ range 8 := fun A _ => by
      have h7 : A.card ≤ 7 := by simpa using card_le_card (subset_univ A)
      exact mem_range.mpr (by omega)
    rw [← sum_fiberwise_of_maps_to hto (fun A => f A.card)]
    apply sum_congr rfl; intro r _
    rw [sum_congr rfl (fun A hA => congrArg f (mem_filter.mp hA).2), sum_const, nsmul_eq_mul]
  have hc_zero (r : ℕ) (hr : r < K.card) : c r = 0 := by
    have : J.filter (fun A => A.card = r) = ∅ := by
      ext A; simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro hA hAr; have := card_le_card (hKsub A hA); omega
    unfold c; rw [this, card_empty]
  have hc_le (r : ℕ) (hr : K.card ≤ r) : c r ≤ (7 - K.card).choose (r - K.card) := by
    have hsub : (J.filter (fun A => A.card = r)).image (· \ K) ⊆
        (univ \ K).powersetCard (r - K.card) := by
      intro B hB
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
      obtain ⟨hAJ, hAr⟩ := mem_filter.mp hA
      refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ A) (Subset.refl K), ?_⟩
      rw [card_sdiff_sub (hKsub A hAJ), hAr]
    have hinj : Set.InjOn (· \ K) ((J.filter (fun A => A.card = r)) : Set (Finset (Fin 7))) := by
      intro A1 h1 A2 h2 heq
      dsimp only at heq
      rw [← sdiff_union_of_subset (hKsub A1 (mem_filter.mp h1).1),
          ← sdiff_union_of_subset (hKsub A2 (mem_filter.mp h2).1), heq]
    calc c r = ((J.filter (fun A => A.card = r)).image (· \ K)).card := (card_image_of_injOn hinj).symm
      _ ≤ ((univ \ K).powersetCard (r - K.card)).card := card_le_card hsub
      _ = (7 - K.card).choose (r - K.card) := by
          rw [card_powersetCard, card_sdiff_sub (subset_univ K), card_univ, Fintype.card_fin]
  have hc7 : c 7 = 1 := by
    obtain ⟨A0, hA0⟩ := hJne
    have huniv : (univ : Finset (Fin 7)) ∈ J :=
      reg14_promote_six Q J hQ hJst A0 hA0 univ (subset_univ _) (by decide)
    have heq : J.filter (fun A => A.card = 7) = {univ} := by
      ext A; simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨_, h7⟩; exact eq_of_subset_of_card_le (subset_univ A) (by simp [h7])
      · rintro rfl; exact ⟨huniv, by decide⟩
    unfold c; rw [heq, card_singleton]
  have hc6 : 7 - K.card ≤ c 6 := by
    have hsub : (univ \ K).image (fun y => (univ : Finset (Fin 7)).erase y) ⊆
        J.filter (fun A => A.card = 6) := by
      intro B hB
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hB
      have hyK : y ∉ K := (mem_sdiff.mp hy).2
      have hnot : ¬ ∀ A ∈ J, y ∈ A := fun h => hyK (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hex : ∃ A ∈ J, y ∉ A := by
        by_contra hnone
        exact hnot (fun A hAJ => by by_contra hyA; exact hnone ⟨A, hAJ, hyA⟩)
      obtain ⟨A, hAJ, hyA⟩ := hex
      have hAsub : A ⊆ univ.erase y := fun z hz => mem_erase.mpr ⟨fun h => hyA (h ▸ hz), mem_univ _⟩
      exact mem_filter.mpr ⟨reg14_promote_six Q J hQ hJst A hAJ _ hAsub (by simp), by simp⟩
    have hinj : Function.Injective (fun y : Fin 7 => (univ : Finset (Fin 7)).erase y) := by
      intro y1 y2 heq
      dsimp only at heq
      by_contra hne
      have : y1 ∈ (univ : Finset (Fin 7)).erase y2 := mem_erase.mpr ⟨hne, mem_univ _⟩
      rw [← heq] at this; exact (mem_erase.mp this).1 rfl
    calc 7 - K.card = (univ \ K).card := by rw [card_sdiff_sub (subset_univ K), card_univ, Fintype.card_fin]
      _ = ((univ \ K).image (fun y => (univ : Finset (Fin 7)).erase y)).card :=
          (card_image_of_injective _ hinj).symm
      _ ≤ c 6 := card_le_card hsub
  have hord_eq : (∑ A ∈ J, maskWeightedOrdinary (fun _ => 1) A) =
      ∑ r ∈ range 8, (c r : ℤ) * (2 * (r : ℤ) - 7) := by
    rw [sum_congr rfl (fun A _ => score_card_formula_ord A), hsum (fun r => 2 * (r : ℤ) - 7)]
  have hint_eq : (∑ A ∈ J, maskWeightedIntrinsic (fun _ => 1) A) =
      ∑ r ∈ range 8, (c r : ℤ) * (2 * (r : ℤ) * (r : ℤ) - 6 * (r : ℤ) - 7) := by
    rw [sum_congr rfl (fun A _ => score_card_formula_int A), hsum (fun r => 2 * (r : ℤ) * (r : ℤ) - 6 * (r : ℤ) - 7)]
  rw [hint_eq, hord_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  by_cases hK4 : 4 ≤ K.card
  · have h0 := hc_zero 0 (by omega); have h1 := hc_zero 1 (by omega)
    have h2 := hc_zero 2 (by omega); have h3 := hc_zero 3 (by omega)
    constructor <;> omega
  · have hKcases : K.card = 1 ∨ K.card = 2 ∨ K.card = 3 := by omega
    rcases hKcases with hK1 | hK2 | hK3
    · have h0 := hc_zero 0 (by omega)
      have h1 := hc_le 1 (by omega); rw [hK1] at h1; norm_num [Nat.choose] at h1
      have h2 := hc_le 2 (by omega); rw [hK1] at h2; norm_num [Nat.choose] at h2
      have h3 := hc_le 3 (by omega); rw [hK1] at h3; norm_num [Nat.choose] at h3
      rw [hK1] at hc6
      by_cases hc1 : c 1 = 0
      · constructor <;> omega
      · -- Some singleton {x₀} is in J, forcing all 8 sets of Q containing x₀ into J!
        have h1pos : 0 < (J.filter (fun A => A.card = 1)).card := by unfold c at hc1; omega
        obtain ⟨S1, hS1⟩ := card_pos.mp h1pos
        obtain ⟨hS1J, hS1c⟩ := mem_filter.mp hS1
        obtain ⟨x₀, rfl⟩ := card_eq_one.mp hS1c
        have hQ8 : Q.filter (fun C => x₀ ∈ C) ⊆ J.filter (fun A => A.card = 4) := by
          intro C hC
          obtain ⟨hCQ, hxC⟩ := mem_filter.mp hC
          have hCJ : C ∈ J := by
            have h := hJst {x₀} hS1J C hCQ
            rwa [union_eq_right.mpr (singleton_subset_iff.mpr hxC)] at h
          exact mem_filter.mpr ⟨hCJ, (mem_powersetCard.mp (hQ.1 hCQ)).2⟩
        have hc4 : 8 ≤ c 4 := by
          calc 8 = (Q.filter (fun C => x₀ ∈ C)).card := (hQ.2.2 x₀).symm
            _ ≤ c 4 := card_le_card hQ8
        constructor <;> omega
    · have h0 := hc_zero 0 (by omega); have h1 := hc_zero 1 (by omega)
      have h2 := hc_le 2 (by omega); rw [hK2] at h2; norm_num [Nat.choose] at h2
      have h3 := hc_le 3 (by omega); rw [hK2] at h3; norm_num [Nat.choose] at h3
      rw [hK2] at hc6
      constructor <;> omega
    · have h0 := hc_zero 0 (by omega); have h1 := hc_zero 1 (by omega); have h2 := hc_zero 2 (by omega)
      have h3 := hc_le 3 (by omega); rw [hK3] at h3; norm_num [Nat.choose] at h3
      rw [hK3] at hc6
      constructor <;> omega

/-- Every aligned regular 14-on-7 family satisfies all 10 universal mask inequalities. -/
private theorem reg14_maskHyp_of_regular (Q J : Finset (Finset (Fin 7))) (c0 k : ℕ)
    (hQ : Reg14Seeds Q)
    (hJcl : ∀ A ∈ J, ∀ B ∈ J, A ∪ B ∈ J)
    (hJst : ∀ A ∈ J, ∀ C ∈ Q, A ∪ C ∈ J)
    (hc0 : c0 = 1 ↔ (∅ : Finset (Fin 7)) ∈ J)
    (hSing : ∀ i : Fin 7, ({i} : Finset (Fin 7)) ∈ J ↔ i.val < k) :
    Reg14MaskHyp c0 k (J.image encodeSubset7) := by
  classical
  let S := J.image encodeSubset7
  have enc_inj : Function.Injective encodeSubset7 :=
    fun A B h => by rw [← decodeSubset_encodeSubset7 A, ← decodeSubset_encodeSubset7 B, h]
  have enc_lt (A : Finset (Fin 7)) : encodeSubset7 A < 128 := by
    have h1 : encodeSubset7 A ≤ encodeSubset7 univ := sum_le_sum_of_subset (subset_univ _)
    have h2 : encodeSubset7 (univ : Finset (Fin 7)) = 127 := by decide
    omega
  have enc_pop (A : Finset (Fin 7)) : pop7 (encodeSubset7 A) = A.card := by
    rw [pop7_eq_card _ (mem_range.mpr (enc_lt A)), decodeSubset_encodeSubset7]
  have enc_bit (A : Finset (Fin 7)) (i : Fin 7) :
      (encodeSubset7 A).testBit i.val = true ↔ i ∈ A := by
    have h : i ∈ decodeSubset 7 (encodeSubset7 A) ↔ i ∈ A := by rw [decodeSubset_encodeSubset7]
    simpa [decodeSubset] using h
  have enc_filter_card (P : Finset (Fin 7) → Prop) [DecidablePred P]
      (P' : ℕ → Prop) [DecidablePred P']
      (hiff : ∀ A ∈ J, P' (encodeSubset7 A) ↔ P A) :
      (S.filter P').card = (J.filter P).card := by
    have heq : S.filter P' = (J.filter P).image encodeSubset7 := by
      ext a
      simp only [S, mem_filter, mem_image]
      constructor
      · rintro ⟨⟨A, hAJ, rfl⟩, hP'⟩; exact ⟨A, ⟨hAJ, (hiff A hAJ).mp hP'⟩, rfl⟩
      · rintro ⟨A, ⟨hAJ, hP⟩, rfl⟩; exact ⟨⟨A, hAJ, rfl⟩, (hiff A hAJ).mpr hP⟩
    rw [heq, card_image_of_injective _ enc_inj]
  have hRank (r : ℕ) : rankCount7 S r = (J.filter (fun A => A.card = r)).card :=
    enc_filter_card _ _ (fun A _ => by rw [enc_pop])
  have hC4At (i : Fin 7) : c4At7 S i = (J.filter (fun A => A.card = 4 ∧ i ∈ A)).card :=
    enc_filter_card _ _ (fun A _ => by rw [enc_pop, enc_bit])
  have hC5At (i : Fin 7) : c5At7 S i = (J.filter (fun A => A.card = 5 ∧ i ∈ A)).card :=
    enc_filter_card _ _ (fun A _ => by rw [enc_pop, enc_bit])
  have hC45XY (i j : Fin 7) :
      c45XY7 S i j = (J.filter (fun A => (A.card = 4 ∨ A.card = 5) ∧ i ∈ A ∧ j ∈ A)).card :=
    enc_filter_card _ _ (fun A _ => by rw [enc_pop, enc_bit, enc_bit])
  have hC45NXY (i j : Fin 7) :
      c45NXY7 S i j = (J.filter (fun A => (A.card = 4 ∨ A.card = 5) ∧ i ∉ A ∧ j ∈ A)).card :=
    enc_filter_card _ _ (fun A _ => by
      rw [enc_pop, enc_bit]
      have hnb : (!(encodeSubset7 A).testBit i.val) = true ↔ i ∉ A := by
        rw [Bool.not_eq_true', Bool.eq_false_iff]; exact not_congr (enc_bit A i)
      rw [hnb])
  have hC4XY (i j : Fin 7) :
      c4XY7 S i j = (J.filter (fun A => A.card = 4 ∧ i ∈ A ∧ j ∈ A)).card :=
    enc_filter_card _ _ (fun A _ => by rw [enc_pop, enc_bit, enc_bit])
  -- Helper: J_r counts
  let J1 := J.filter (fun A => A.card = 1)
  let J2 := J.filter (fun A => A.card = 2)
  let J3 := J.filter (fun A => A.card = 3)
  let J4 := J.filter (fun A => A.card = 4)
  let J5 := J.filter (fun A => A.card = 5)
  -- Helper: double counting 2*c1 <= c4
  have hdc14 : 2 * J1.card ≤ J4.card := by
    have h8 : 8 * J1.card = ∑ A ∈ J1, (Q.filter (fun C => A ⊆ C)).card := by
      have hconst (A : Finset (Fin 7)) (hA : A ∈ J1) : (Q.filter (fun C => A ⊆ C)).card = 8 := by
        obtain ⟨x, rfl⟩ := card_eq_one.mp (mem_filter.mp hA).2
        have : Q.filter (fun C => ({x} : Finset (Fin 7)) ⊆ C) = Q.filter (fun C => x ∈ C) := by
          ext C; simp
        rw [this]; exact hQ.2.2 x
      rw [sum_congr rfl hconst, sum_const, nat_smul_eq_mul, mul_comm]
    have hle : ∑ A ∈ J1, (Q.filter (fun C => A ⊆ C)).card ≤ 4 * J4.card := by
      calc ∑ A ∈ J1, (Q.filter (fun C => A ⊆ C)).card
          ≤ ∑ A ∈ J1, (J4.filter (fun C => A ⊆ C)).card := by
            apply sum_le_sum; intro A hA
            apply card_le_card; intro C hC
            obtain ⟨hCQ, hAC⟩ := mem_filter.mp hC
            have hCJ : C ∈ J := by
              have h := hJst A (mem_filter.mp hA).1 C hCQ
              rwa [union_eq_right.mpr hAC] at h
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨hCJ, (mem_powersetCard.mp (hQ.1 hCQ)).2⟩, hAC⟩
        _ = ∑ C ∈ J4, (J1.filter (fun A => A ⊆ C)).card := by
            simp only [card_eq_sum_ones, sum_filter]; exact sum_comm
        _ ≤ ∑ _C ∈ J4, 4 := by
            apply sum_le_sum; intro C hC
            have hsub : J1.filter (fun A => A ⊆ C) ⊆ C.powersetCard 1 := fun A hA =>
              mem_powersetCard.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp (mem_filter.mp hA).1).2⟩
            calc (J1.filter (fun A => A ⊆ C)).card ≤ (C.powersetCard 1).card := card_le_card hsub
              _ = 4 := by rw [card_powersetCard, (mem_filter.mp hC).2]; decide
        _ = 4 * J4.card := by rw [sum_const, nat_smul_eq_mul, mul_comm]
    omega
  -- Helper: double counting 6*c1 <= 5*c5
  have hdc15 : 6 * J1.card ≤ 5 * J5.card := by
    have h6 : 6 * J1.card = ∑ A ∈ J1, (Q.filter (fun C => Disjoint A C)).card := by
      have hconst (A : Finset (Fin 7)) (hA : A ∈ J1) : (Q.filter (fun C => Disjoint A C)).card = 6 := by
        obtain ⟨x, rfl⟩ := card_eq_one.mp (mem_filter.mp hA).2
        have : Q.filter (fun C => Disjoint ({x} : Finset (Fin 7)) C) = Q.filter (fun C => x ∉ C) := by
          ext C; simp
        rw [this]; exact reg14_avoid_six Q hQ x
      rw [sum_congr rfl hconst, sum_const, nat_smul_eq_mul, mul_comm]
    have hle : ∑ A ∈ J1, (Q.filter (fun C => Disjoint A C)).card ≤ 5 * J5.card := by
      calc ∑ A ∈ J1, (Q.filter (fun C => Disjoint A C)).card
          ≤ ∑ A ∈ J1, (J5.filter (fun E => A ⊆ E)).card := by
            apply sum_le_sum; intro A hA
            have hinj : Set.InjOn (fun C => A ∪ C) ((Q.filter (fun C => Disjoint A C)) : Set (Finset (Fin 7))) := by
              intro C1 h1 C2 h2 heq
              have hd1 := (mem_filter.mp h1).2
              have hd2 := (mem_filter.mp h2).2
              have := congrArg (· \ A) heq
              simpa [union_sdiff_cancel_left hd1, union_sdiff_cancel_left hd2] using this
            rw [← card_image_of_injOn hinj]
            apply card_le_card; intro E hE
            obtain ⟨C, hC, rfl⟩ := mem_image.mp hE
            obtain ⟨hCQ, hdisj⟩ := mem_filter.mp hC
            have hA1 := (mem_filter.mp hA).2
            have hC4 := (mem_powersetCard.mp (hQ.1 hCQ)).2
            have hE5 : (A ∪ C).card = 5 := by rw [card_union_of_disjoint hdisj, hA1, hC4]
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨hJst A (mem_filter.mp hA).1 C hCQ, hE5⟩, subset_union_left⟩
        _ = ∑ E ∈ J5, (J1.filter (fun A => A ⊆ E)).card := by
            simp only [card_eq_sum_ones, sum_filter]; exact sum_comm
        _ ≤ ∑ _E ∈ J5, 5 := by
            apply sum_le_sum; intro E hE
            have hsub : J1.filter (fun A => A ⊆ E) ⊆ E.powersetCard 1 := fun A hA =>
              mem_powersetCard.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp (mem_filter.mp hA).1).2⟩
            calc (J1.filter (fun A => A ⊆ E)).card ≤ (E.powersetCard 1).card := card_le_card hsub
              _ = 5 := by rw [card_powersetCard, (mem_filter.mp hE).2]; decide
        _ = 5 * J5.card := by rw [sum_const, nat_smul_eq_mul, mul_comm]
    omega
  -- Helper: double counting 4*c2 <= 3*c4 + 5*c5
  have hdc245 : 4 * J2.card ≤ 3 * J4.card + 5 * J5.card := by
    have h16 (P : Finset (Fin 7)) (hP : P ∈ J2) :
        16 = 2 * (Q.filter (fun C => (P ∩ C).card = 2)).card +
             (Q.filter (fun C => (P ∩ C).card = 1)).card := by
      have hsumP : ∑ C ∈ Q, (P ∩ C).card = 16 := by
        have h1 : ∑ C ∈ Q, (P ∩ C).card = ∑ x ∈ P, (Q.filter (fun C => x ∈ C)).card := by
          simp only [card_eq_sum_ones, sum_filter]
          calc ∑ C ∈ Q, ∑ x ∈ P ∩ C, 1
              = ∑ C ∈ Q, ∑ x ∈ P, if x ∈ C then 1 else 0 := by
                apply sum_congr rfl; intro C _
                rw [← sum_filter, show P.filter (fun x => x ∈ C) = P ∩ C from by ext x; simp]
            _ = ∑ x ∈ P, ∑ C ∈ Q, if x ∈ C then 1 else 0 := sum_comm
        rw [h1, sum_congr rfl (fun x _ => hQ.2.2 x), sum_const, nat_smul_eq_mul, (mem_filter.mp hP).2]
      have hpart : ∑ C ∈ Q, (P ∩ C).card =
          2 * (Q.filter (fun C => (P ∩ C).card = 2)).card +
          (Q.filter (fun C => (P ∩ C).card = 1)).card := by
        have hle2 : ∀ C ∈ Q, (P ∩ C).card ≤ 2 := fun C _ =>
          (card_le_card inter_subset_left).trans (by rw [(mem_filter.mp hP).2])
        have hsp : ∑ C ∈ Q, (P ∩ C).card =
            ∑ C ∈ Q, ((if (P ∩ C).card = 2 then 2 else 0) + (if (P ∩ C).card = 1 then 1 else 0)) := by
          apply sum_congr rfl; intro C hC
          have := hle2 C hC
          have hcases : (P ∩ C).card = 0 ∨ (P ∩ C).card = 1 ∨ (P ∩ C).card = 2 := by omega
          rcases hcases with h|h|h <;> simp [h]
        rw [hsp, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
            nat_smul_eq_mul, nat_smul_eq_mul, mul_comm, mul_one]
      omega
    have htot : 16 * J2.card =
        2 * (∑ P ∈ J2, (Q.filter (fun C => (P ∩ C).card = 2)).card) +
        (∑ P ∈ J2, (Q.filter (fun C => (P ∩ C).card = 1)).card) := by
      calc 16 * J2.card = ∑ _P ∈ J2, 16 := by rw [sum_const, nat_smul_eq_mul, mul_comm]
        _ = ∑ P ∈ J2, (2 * (Q.filter (fun C => (P ∩ C).card = 2)).card +
              (Q.filter (fun C => (P ∩ C).card = 1)).card) := sum_congr rfl h16
        _ = _ := by rw [sum_add_distrib, ← mul_sum]
    have hterm1 : ∑ P ∈ J2, (Q.filter (fun C => (P ∩ C).card = 2)).card ≤ 6 * J4.card := by
      calc ∑ P ∈ J2, (Q.filter (fun C => (P ∩ C).card = 2)).card
          ≤ ∑ P ∈ J2, (J4.filter (fun C => P ⊆ C)).card := by
            apply sum_le_sum; intro P hP
            apply card_le_card; intro C hC
            obtain ⟨hCQ, hPC2⟩ := mem_filter.mp hC
            have hPC : P ⊆ C := by
              have heq : P ∩ C = P := eq_of_subset_of_card_le inter_subset_left (by rw [hPC2, (mem_filter.mp hP).2])
              exact heq ▸ inter_subset_right
            have hCJ : C ∈ J := by
              have h := hJst P (mem_filter.mp hP).1 C hCQ
              rwa [union_eq_right.mpr hPC] at h
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨hCJ, (mem_powersetCard.mp (hQ.1 hCQ)).2⟩, hPC⟩
        _ = ∑ C ∈ J4, (J2.filter (fun P => P ⊆ C)).card := by
            simp only [card_eq_sum_ones, sum_filter]; exact sum_comm
        _ ≤ ∑ _C ∈ J4, 6 := by
            apply sum_le_sum; intro C hC
            have hsub : J2.filter (fun P => P ⊆ C) ⊆ C.powersetCard 2 := fun P hP =>
              mem_powersetCard.mpr ⟨(mem_filter.mp hP).2, (mem_filter.mp (mem_filter.mp hP).1).2⟩
            calc (J2.filter (fun P => P ⊆ C)).card ≤ (C.powersetCard 2).card := card_le_card hsub
              _ = 6 := by rw [card_powersetCard, (mem_filter.mp hC).2]; decide
        _ = 6 * J4.card := by rw [sum_const, nat_smul_eq_mul, mul_comm]
    have hterm2 : ∑ P ∈ J2, (Q.filter (fun C => (P ∩ C).card = 1)).card ≤ 20 * J5.card := by
      -- Count pairs (P, C) with P ∈ J2, C ∈ Q, |P ∩ C| = 1; map to E = P ∪ C ∈ J5!
      let Pairs := (J2 ×ˢ Q).filter (fun pc => (pc.1 ∩ pc.2).card = 1)
      have hPairs_card : Pairs.card = ∑ P ∈ J2, (Q.filter (fun C => (P ∩ C).card = 1)).card := by
        rw [card_eq_sum_ones, sum_filter, sum_product]
        apply sum_congr rfl; intro P _
        rw [← sum_filter, sum_const, nat_smul_eq_mul, mul_one]
      have hto : ∀ pc ∈ Pairs, pc.1 ∪ pc.2 ∈ J5 := by
        intro pc hpc
        obtain ⟨hmem, h1⟩ := mem_filter.mp hpc
        obtain ⟨hP, hC⟩ := mem_product.mp hmem
        have hP2 := (mem_filter.mp hP).2
        have hC4 := (mem_powersetCard.mp (hQ.1 hC)).2
        have h5 : (pc.1 ∪ pc.2).card = 5 := by
          have := card_union_add_card_inter pc.1 pc.2; omega
        exact mem_filter.mpr ⟨hJst pc.1 (mem_filter.mp hP).1 pc.2 hC, h5⟩
      have hfib : Pairs.card = ∑ E ∈ J5, (Pairs.filter (fun pc => pc.1 ∪ pc.2 = E)).card := by
        rw [card_eq_sum_ones, ← sum_fiberwise_of_maps_to hto (fun _ => 1)]
        apply sum_congr rfl; intro E _; rw [sum_const, nat_smul_eq_mul, mul_one]
      have hfib_le (E : Finset (Fin 7)) (hE : E ∈ J5) :
          (Pairs.filter (fun pc => pc.1 ∪ pc.2 = E)).card ≤ 20 := by
        have hsub : Pairs.filter (fun pc => pc.1 ∪ pc.2 = E) ⊆
            (E.powersetCard 2 ×ˢ E.powersetCard 4).filter (fun pc => (pc.1 ∩ pc.2).card = 1) := by
          intro pc hpc
          obtain ⟨hP, hEq⟩ := mem_filter.mp hpc
          obtain ⟨hmem, h1⟩ := mem_filter.mp hP
          obtain ⟨hP2, hCQ⟩ := mem_product.mp hmem
          refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨hEq ▸ subset_union_left, (mem_filter.mp hP2).2⟩,
            mem_powersetCard.mpr ⟨hEq ▸ subset_union_right, (mem_powersetCard.mp (hQ.1 hCQ)).2⟩⟩, h1⟩
        have h20 : ((E.powersetCard 2 ×ˢ E.powersetCard 4).filter (fun pc => (pc.1 ∩ pc.2).card = 1)).card ≤ 20 := by
          have hcard : ((E.powersetCard 2 ×ˢ E.powersetCard 4).filter (fun pc => (pc.1 ∩ pc.2).card = 1)).card =
              ∑ C ∈ E.powersetCard 4, ((E.powersetCard 2).filter (fun P => (P ∩ C).card = 1)).card := by
            rw [card_eq_sum_ones, sum_filter, sum_product, sum_comm]
            apply sum_congr rfl; intro C _
            rw [← sum_filter, sum_const, nat_smul_eq_mul, mul_one]
          rw [hcard]
          have hE5 := (mem_filter.mp hE).2
          have hper (C : Finset (Fin 7)) (hC : C ∈ E.powersetCard 4) :
              ((E.powersetCard 2).filter (fun P => (P ∩ C).card = 1)).card ≤ 4 := by
            obtain ⟨hCE, hC4⟩ := mem_powersetCard.mp hC
            have hdiff1 : (E \ C).card = 1 := by rw [card_sdiff_sub hCE, hE5, hC4]
            obtain ⟨z, hz⟩ := card_eq_one.mp hdiff1
            have hsubC : (E.powersetCard 2).filter (fun P => (P ∩ C).card = 1) ⊆
                C.image (fun w => {z, w}) := by
              intro P hP
              obtain ⟨hP2, h1⟩ := mem_filter.mp hP
              obtain ⟨hPE, hPc⟩ := mem_powersetCard.mp hP2
              obtain ⟨w, hw⟩ := card_eq_one.mp h1
              have hwPC : w ∈ P ∩ C := hw ▸ mem_singleton_self w
              have hPdiff : (P \ C).card = 1 := by
                have := card_sdiff_add_card_inter P C; omega
              have hPdiff_sub : P \ C ⊆ E \ C := sdiff_subset_sdiff hPE (Subset.refl C)
              have hPdiff_eq : P \ C = {z} := eq_of_subset_of_card_le (hz ▸ hPdiff_sub) (by rw [card_singleton, hPdiff])
              have hPeq : P = {z, w} := by
                rw [← sdiff_union_inter P C, hPdiff_eq, hw]; rfl
              exact mem_image.mpr ⟨w, (mem_inter.mp hwPC).2, hPeq.symm⟩
            calc ((E.powersetCard 2).filter (fun P => (P ∩ C).card = 1)).card
                ≤ (C.image (fun w => {z, w})).card := card_le_card hsubC
              _ ≤ C.card := card_image_le
              _ = 4 := hC4
          calc ∑ C ∈ E.powersetCard 4, ((E.powersetCard 2).filter (fun P => (P ∩ C).card = 1)).card
              ≤ ∑ _C ∈ E.powersetCard 4, 4 := sum_le_sum hper
            _ = 20 := by rw [sum_const, nat_smul_eq_mul, card_powersetCard, hE5]; decide
        exact (card_le_card hsub).trans h20
      calc ∑ P ∈ J2, (Q.filter (fun C => (P ∩ C).card = 1)).card
          = Pairs.card := hPairs_card.symm
        _ = ∑ E ∈ J5, (Pairs.filter (fun pc => pc.1 ∪ pc.2 = E)).card := hfib
        _ ≤ ∑ _E ∈ J5, 20 := sum_le_sum hfib_le
        _ = 20 * J5.card := by rw [sum_const, nat_smul_eq_mul, mul_comm]
    omega
  -- Helper: double counting 5*c3 <= 4*c4 + 15*c5
  have hdc345 : 5 * J3.card ≤ 4 * J4.card + 15 * J5.card := by
    have h10 (T : Finset (Fin 7)) (hT : T ∈ J3) :
        10 ≤ 2 * (Q.filter (fun C => (T ∩ C).card = 3)).card +
             (Q.filter (fun C => (T ∩ C).card = 2)).card := by
      have hsumT : ∑ C ∈ Q, (T ∩ C).card = 24 := by
        have h1 : ∑ C ∈ Q, (T ∩ C).card = ∑ x ∈ T, (Q.filter (fun C => x ∈ C)).card := by
          simp only [card_eq_sum_ones, sum_filter]
          calc ∑ C ∈ Q, ∑ x ∈ T ∩ C, 1
              = ∑ C ∈ Q, ∑ x ∈ T, if x ∈ C then 1 else 0 := by
                apply sum_congr rfl; intro C _
                rw [← sum_filter, show T.filter (fun x => x ∈ C) = T ∩ C from by ext x; simp]
            _ = ∑ x ∈ T, ∑ C ∈ Q, if x ∈ C then 1 else 0 := sum_comm
        rw [h1, sum_congr rfl (fun x _ => hQ.2.2 x), sum_const, nat_smul_eq_mul, (mem_filter.mp hT).2]
      have hle3 : ∀ C ∈ Q, (T ∩ C).card ≤ 3 := fun C _ =>
        (card_le_card inter_subset_left).trans (by rw [(mem_filter.mp hT).2])
      have hbound : ∑ C ∈ Q, (T ∩ C).card ≤
          ∑ C ∈ Q, (1 + (if (T ∩ C).card = 3 then 2 else 0) + (if (T ∩ C).card = 2 then 1 else 0)) := by
        apply sum_le_sum; intro C hC
        have := hle3 C hC
        have hcases : (T ∩ C).card = 0 ∨ (T ∩ C).card = 1 ∨ (T ∩ C).card = 2 ∨ (T ∩ C).card = 3 := by omega
        rcases hcases with h|h|h|h <;> simp [h]
      rw [sum_add_distrib, sum_add_distrib, sum_const, nat_smul_eq_mul, mul_one, hQ.2.1,
          ← sum_filter, ← sum_filter, sum_const, sum_const, nat_smul_eq_mul, nat_smul_eq_mul,
          mul_comm _ 2, mul_one] at hbound
      omega
    have htot : 10 * J3.card ≤
        2 * (∑ T ∈ J3, (Q.filter (fun C => (T ∩ C).card = 3)).card) +
        (∑ T ∈ J3, (Q.filter (fun C => (T ∩ C).card = 2)).card) := by
      calc 10 * J3.card = ∑ _T ∈ J3, 10 := by rw [sum_const, nat_smul_eq_mul, mul_comm]
        _ ≤ ∑ T ∈ J3, (2 * (Q.filter (fun C => (T ∩ C).card = 3)).card +
              (Q.filter (fun C => (T ∩ C).card = 2)).card) := sum_le_sum h10
        _ = _ := by rw [sum_add_distrib, ← mul_sum]
    have hterm1 : ∑ T ∈ J3, (Q.filter (fun C => (T ∩ C).card = 3)).card ≤ 4 * J4.card := by
      calc ∑ T ∈ J3, (Q.filter (fun C => (T ∩ C).card = 3)).card
          ≤ ∑ T ∈ J3, (J4.filter (fun C => T ⊆ C)).card := by
            apply sum_le_sum; intro T hT
            apply card_le_card; intro C hC
            obtain ⟨hCQ, hTC3⟩ := mem_filter.mp hC
            have hTC : T ⊆ C := by
              have heq : T ∩ C = T := eq_of_subset_of_card_le inter_subset_left (by rw [hTC3, (mem_filter.mp hT).2])
              exact heq ▸ inter_subset_right
            have hCJ : C ∈ J := by
              have h := hJst T (mem_filter.mp hT).1 C hCQ
              rwa [union_eq_right.mpr hTC] at h
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨hCJ, (mem_powersetCard.mp (hQ.1 hCQ)).2⟩, hTC⟩
        _ = ∑ C ∈ J4, (J3.filter (fun T => T ⊆ C)).card := by
            simp only [card_eq_sum_ones, sum_filter]; exact sum_comm
        _ ≤ ∑ _C ∈ J4, 4 := by
            apply sum_le_sum; intro C hC
            have hsub : J3.filter (fun T => T ⊆ C) ⊆ C.powersetCard 3 := fun T hT =>
              mem_powersetCard.mpr ⟨(mem_filter.mp hT).2, (mem_filter.mp (mem_filter.mp hT).1).2⟩
            calc (J3.filter (fun T => T ⊆ C)).card ≤ (C.powersetCard 3).card := card_le_card hsub
              _ = 4 := by rw [card_powersetCard, (mem_filter.mp hC).2]; decide
        _ = 4 * J4.card := by rw [sum_const, nat_smul_eq_mul, mul_comm]
    have hterm2 : ∑ T ∈ J3, (Q.filter (fun C => (T ∩ C).card = 2)).card ≤ 30 * J5.card := by
      let Pairs := (J3 ×ˢ Q).filter (fun tc => (tc.1 ∩ tc.2).card = 2)
      have hPairs_card : Pairs.card = ∑ T ∈ J3, (Q.filter (fun C => (T ∩ C).card = 2)).card := by
        rw [card_eq_sum_ones, sum_filter, sum_product]
        apply sum_congr rfl; intro T _
        rw [← sum_filter, sum_const, nat_smul_eq_mul, mul_one]
      have hto : ∀ tc ∈ Pairs, tc.1 ∪ tc.2 ∈ J5 := by
        intro tc htc
        obtain ⟨hmem, h2⟩ := mem_filter.mp htc
        obtain ⟨hT, hC⟩ := mem_product.mp hmem
        have hT3 := (mem_filter.mp hT).2
        have hC4 := (mem_powersetCard.mp (hQ.1 hC)).2
        have h5 : (tc.1 ∪ tc.2).card = 5 := by
          have := card_union_add_card_inter tc.1 tc.2; omega
        exact mem_filter.mpr ⟨hJst tc.1 (mem_filter.mp hT).1 tc.2 hC, h5⟩
      have hfib : Pairs.card = ∑ E ∈ J5, (Pairs.filter (fun tc => tc.1 ∪ tc.2 = E)).card := by
        rw [card_eq_sum_ones, ← sum_fiberwise_of_maps_to hto (fun _ => 1)]
        apply sum_congr rfl; intro E _; rw [sum_const, nat_smul_eq_mul, mul_one]
      have hfib_le (E : Finset (Fin 7)) (hE : E ∈ J5) :
          (Pairs.filter (fun tc => tc.1 ∪ tc.2 = E)).card ≤ 30 := by
        have hsub : Pairs.filter (fun tc => tc.1 ∪ tc.2 = E) ⊆
            (E.powersetCard 3 ×ˢ E.powersetCard 4).filter (fun tc => (tc.1 ∩ tc.2).card = 2) := by
          intro tc htc
          obtain ⟨hP, hEq⟩ := mem_filter.mp htc
          obtain ⟨hmem, h2⟩ := mem_filter.mp hP
          obtain ⟨hT3, hCQ⟩ := mem_product.mp hmem
          refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨hEq ▸ subset_union_left, (mem_filter.mp hT3).2⟩,
            mem_powersetCard.mpr ⟨hEq ▸ subset_union_right, (mem_powersetCard.mp (hQ.1 hCQ)).2⟩⟩, h2⟩
        have h30 : ((E.powersetCard 3 ×ˢ E.powersetCard 4).filter (fun tc => (tc.1 ∩ tc.2).card = 2)).card ≤ 30 := by
          have hcard : ((E.powersetCard 3 ×ˢ E.powersetCard 4).filter (fun tc => (tc.1 ∩ tc.2).card = 2)).card =
              ∑ C ∈ E.powersetCard 4, ((E.powersetCard 3).filter (fun T => (T ∩ C).card = 2)).card := by
            rw [card_eq_sum_ones, sum_filter, sum_product, sum_comm]
            apply sum_congr rfl; intro C _
            rw [← sum_filter, sum_const, nat_smul_eq_mul, mul_one]
          rw [hcard]
          have hE5 := (mem_filter.mp hE).2
          have hper (C : Finset (Fin 7)) (hC : C ∈ E.powersetCard 4) :
              ((E.powersetCard 3).filter (fun T => (T ∩ C).card = 2)).card ≤ 6 := by
            obtain ⟨hCE, hC4⟩ := mem_powersetCard.mp hC
            have hdiff1 : (E \ C).card = 1 := by rw [card_sdiff_sub hCE, hE5, hC4]
            obtain ⟨z, hz⟩ := card_eq_one.mp hdiff1
            have hsubC : (E.powersetCard 3).filter (fun T => (T ∩ C).card = 2) ⊆
                (C.powersetCard 2).image (fun P => insert z P) := by
              intro T hT
              obtain ⟨hT3, h2⟩ := mem_filter.mp hT
              obtain ⟨hTE, hTc⟩ := mem_powersetCard.mp hT3
              have hTdiff : (T \ C).card = 1 := by
                have := card_sdiff_add_card_inter T C; omega
              have hTdiff_sub : T \ C ⊆ E \ C := sdiff_subset_sdiff hTE (Subset.refl C)
              have hTdiff_eq : T \ C = {z} := eq_of_subset_of_card_le (hz ▸ hTdiff_sub) (by rw [card_singleton, hTdiff])
              have hTeq : T = insert z (T ∩ C) := by
                calc T = (T \ C) ∪ (T ∩ C) := (sdiff_union_inter T C).symm
                  _ = {z} ∪ (T ∩ C) := by rw [hTdiff_eq]
                  _ = insert z (T ∩ C) := rfl
              exact mem_image.mpr ⟨T ∩ C, mem_powersetCard.mpr ⟨inter_subset_right, h2⟩, hTeq.symm⟩
            calc ((E.powersetCard 3).filter (fun T => (T ∩ C).card = 2)).card
                ≤ ((C.powersetCard 2).image (fun P => insert z P)).card := card_le_card hsubC
              _ ≤ (C.powersetCard 2).card := card_image_le
              _ = 6 := by rw [card_powersetCard, hC4]; decide
          calc ∑ C ∈ E.powersetCard 4, ((E.powersetCard 3).filter (fun T => (T ∩ C).card = 2)).card
              ≤ ∑ _C ∈ E.powersetCard 4, 6 := sum_le_sum hper
            _ = 30 := by rw [sum_const, nat_smul_eq_mul, card_powersetCard, hE5]; decide
        exact (card_le_card hsub).trans h30
      calc ∑ T ∈ J3, (Q.filter (fun C => (T ∩ C).card = 2)).card
          = Pairs.card := hPairs_card.symm
        _ = ∑ E ∈ J5, (Pairs.filter (fun tc => tc.1 ∪ tc.2 = E)).card := hfib
        _ ≤ ∑ _E ∈ J5, 30 := sum_le_sum hfib_le
        _ = 30 * J5.card := by rw [sum_const, nat_smul_eq_mul, mul_comm]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- sub
    intro a ha
    obtain ⟨A, _, rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (enc_lt A)
  · -- cl
    intro a ha b hb
    obtain ⟨A, hAJ, rfl⟩ := mem_image.mp ha
    obtain ⟨B, hBJ, rfl⟩ := mem_image.mp hb
    have hor : encodeSubset7 A ||| encodeSubset7 B = encodeSubset7 (A ∪ B) := by
      apply decodeSubset_inj_below 7 (Nat.or_lt_two_pow (enc_lt A) (enc_lt B)) (enc_lt (A ∪ B))
      rw [decodeSubset_or, decodeSubset_encodeSubset7, decodeSubset_encodeSubset7, decodeSubset_encodeSubset7]
    rw [hor]; exact mem_image_of_mem encodeSubset7 (hJcl A hAJ B hBJ)
  · -- dc14
    rw [hRank 1, hRank 4]; exact hdc14
  · -- dc15
    rw [hRank 1, hRank 5]; exact hdc15
  · -- dc245
    rw [hRank 2, hRank 4, hRank 5]; exact hdc245
  · -- dc345
    rw [hRank 3, hRank 4, hRank 5]; exact hdc345
  · -- c4ge
    intro i
    rw [hC4At i]
    by_cases hi : c0 = 1 ∨ i.val < k
    · simp only [hi, ite_true]
      have hsub : Q.filter (fun C => i ∈ C) ⊆ J.filter (fun A => A.card = 4 ∧ i ∈ A) := by
        intro C hC
        obtain ⟨hCQ, hiC⟩ := mem_filter.mp hC
        have hCJ : C ∈ J := by
          rcases hi with h1 | hlt
          · have h := hJst ∅ (hc0.mp h1) C hCQ; rwa [empty_union] at h
          · have h := hJst {i} ((hSing i).mpr hlt) C hCQ
            rwa [union_eq_right.mpr (singleton_subset_iff.mpr hiC)] at h
        exact mem_filter.mpr ⟨hCJ, (mem_powersetCard.mp (hQ.1 hCQ)).2, hiC⟩
      calc 8 = (Q.filter (fun C => i ∈ C)).card := (hQ.2.2 i).symm
        _ ≤ _ := card_le_card hsub
    · simp only [hi, ite_false]
      have hi_ge : k ≤ i.val := by omega
      -- Sets in Q containing i that intersect W = {j | j.val < k} are all in J!
      let W : Finset (Fin 7) := univ.filter (fun j => j.val < k)
      have hsub : (Q.filter (fun C => i ∈ C ∧ ∃ j ∈ W, j ∈ C)) ⊆ J.filter (fun A => A.card = 4 ∧ i ∈ A) := by
        intro C hC
        obtain ⟨hCQ, hiC, j, hjW, hjC⟩ := mem_filter.mp hC
        have hjJ : ({j} : Finset (Fin 7)) ∈ J := (hSing j).mpr (mem_filter.mp hjW).2
        have hCJ : C ∈ J := by
          have h := hJst {j} hjJ C hCQ
          rwa [union_eq_right.mpr (singleton_subset_iff.mpr hjC)] at h
        exact mem_filter.mpr ⟨hCJ, (mem_powersetCard.mp (hQ.1 hCQ)).2, hiC⟩
      have hW_card : W.card = k := by
        have hk7 : k ≤ 6 := by have := i.isLt; omega
        have heq : W = (range k).attach.image (fun x => ⟨x.val, by have := mem_range.mp x.property; omega⟩) := by
          ext j; simp only [W, mem_filter, mem_univ, true_and, mem_image, mem_attach, true_and, Subtype.exists]
          constructor
          · intro hj; exact ⟨j.val, mem_range.mpr hj, Fin.ext rfl⟩
          · rintro ⟨m, hm, rfl⟩; exact mem_range.mp hm
        rw [heq, card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
            card_attach, card_range]
      have hhi : i ∉ W := fun h => by have := (mem_filter.mp h).2; omega
      have hrem_card : ((univ : Finset (Fin 7)).erase i \ W).card = 6 - k := by
        have hWsub : W ⊆ (univ : Finset (Fin 7)).erase i := fun j hj =>
          mem_erase.mpr ⟨fun h => hhi (h ▸ hj), mem_univ _⟩
        rw [card_sdiff_sub hWsub, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, hW_card]
      have havoid_le : (Q.filter (fun C => i ∈ C ∧ ¬ ∃ j ∈ W, j ∈ C)).card ≤ (6 - k).choose 3 := by
        have hsubA : (Q.filter (fun C => i ∈ C ∧ ¬ ∃ j ∈ W, j ∈ C)).image (·.erase i) ⊆
            ((univ : Finset (Fin 7)).erase i \ W).powersetCard 3 := by
          intro B hB
          obtain ⟨C, hC, rfl⟩ := mem_image.mp hB
          obtain ⟨hCQ, hiC, hno⟩ := mem_filter.mp hC
          refine mem_powersetCard.mpr ⟨?_, by rw [card_erase_of_mem hiC, (mem_powersetCard.mp (hQ.1 hCQ)).2]⟩
          intro y hy
          exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hy).1, mem_univ _⟩,
            fun hyW => hno ⟨y, hyW, (mem_erase.mp hy).2⟩⟩
        have hinj : Set.InjOn (·.erase i) ((Q.filter (fun C => i ∈ C ∧ ¬ ∃ j ∈ W, j ∈ C)) : Set (Finset (Fin 7))) := by
          intro C1 h1 C2 h2 heq
          dsimp only at heq
          rw [← insert_erase (mem_filter.mp h1).2.1, ← insert_erase (mem_filter.mp h2).2.1, heq]
        calc _ = ((Q.filter (fun C => i ∈ C ∧ ¬ ∃ j ∈ W, j ∈ C)).image (·.erase i)).card :=
                (card_image_of_injOn hinj).symm
          _ ≤ (((univ : Finset (Fin 7)).erase i \ W).powersetCard 3).card := card_le_card hsubA
          _ = (6 - k).choose 3 := by rw [card_powersetCard, hrem_card]
      have hsplitQ : (Q.filter (fun C => i ∈ C ∧ ∃ j ∈ W, j ∈ C)).card +
          (Q.filter (fun C => i ∈ C ∧ ¬ ∃ j ∈ W, j ∈ C)).card = 8 := by
        rw [← card_union_of_disjoint]
        · have heq : Q.filter (fun C => i ∈ C ∧ ∃ j ∈ W, j ∈ C) ∪
              Q.filter (fun C => i ∈ C ∧ ¬ ∃ j ∈ W, j ∈ C) = Q.filter (fun C => i ∈ C) := by
            ext C; simp only [mem_union, mem_filter]
            by_cases h : ∃ j ∈ W, j ∈ C <;> simp [h]
          rw [heq]; exact hQ.2.2 i
        · exact disjoint_left.mpr (fun C h1 h2 => (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2)
      have hcard_le := card_le_card hsub
      have hkcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
        have := i.isLt; omega
      rcases hkcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [c4Lb7]
      · -- k = 1: use reg14_pair_common with j = 0 ∈ W!
        have h0W : (0 : Fin 7) ∈ W := mem_filter.mpr ⟨mem_univ _, by decide⟩
        have h2 := reg14_pair_common Q hQ i 0
        have hsub0 : Q.filter (fun C => i ∈ C ∧ (0 : Fin 7) ∈ C) ⊆
            Q.filter (fun C => i ∈ C ∧ ∃ j ∈ W, j ∈ C) := fun C hC =>
          mem_filter.mpr ⟨(mem_filter.mp hC).1, (mem_filter.mp hC).2.1, ⟨0, h0W, (mem_filter.mp hC).2.2⟩⟩
        have := card_le_card hsub0
        simp only [c4Lb7]; omega
      · have hch : (6 - 2 : ℕ).choose 3 = 4 := by decide
        rw [hch] at havoid_le; simp only [c4Lb7]; omega
      · have hch : (6 - 3 : ℕ).choose 3 = 1 := by decide
        rw [hch] at havoid_le; simp only [c4Lb7]; omega
      · have hch : (6 - 4 : ℕ).choose 3 = 0 := by decide
        rw [hch] at havoid_le; simp only [c4Lb7]; omega
      · have hch : (6 - 5 : ℕ).choose 3 = 0 := by decide
        rw [hch] at havoid_le; simp only [c4Lb7]; omega
      · have hch : (6 - 6 : ℕ).choose 3 = 0 := by decide
        rw [hch] at havoid_le; simp only [c4Lb7]; omega
  · -- c5ge
    intro i hi
    rw [hC5At i]
    by_cases hlt : i.val < k
    · simp only [hlt, ite_true]
      have hiJ : ({i} : Finset (Fin 7)) ∈ J := (hSing i).mpr hlt
      have hinj : Set.InjOn (fun C => insert i C) ((Q.filter (fun C => i ∉ C)) : Set (Finset (Fin 7))) := by
        intro C1 h1 C2 h2 heq
        have := congrArg (·.erase i) heq
        rwa [erase_insert (mem_filter.mp h1).2, erase_insert (mem_filter.mp h2).2] at this
      have hsub : (Q.filter (fun C => i ∉ C)).image (fun C => insert i C) ⊆
          J.filter (fun A => A.card = 5 ∧ i ∈ A) := by
        intro E hE
        obtain ⟨C, hC, rfl⟩ := mem_image.mp hE
        obtain ⟨hCQ, hiC⟩ := mem_filter.mp hC
        have hEJ : insert i C ∈ J := by
          have h := hJst {i} hiJ C hCQ
          rwa [singleton_union] at h
        exact mem_filter.mpr ⟨hEJ, by rw [card_insert_of_notMem hiC, (mem_powersetCard.mp (hQ.1 hCQ)).2], mem_insert_self _ _⟩
      calc 6 = (Q.filter (fun C => i ∉ C)).card := (reg14_avoid_six Q hQ i).symm
        _ = ((Q.filter (fun C => i ∉ C)).image (fun C => insert i C)).card := (card_image_of_injOn hinj).symm
        _ ≤ _ := card_le_card hsub
    · simp only [hlt, ite_false]
      have h1 : c0 = 1 := by rcases hi with h1 | h; exact h1; exact absurd h hlt
      have hEmpty : (∅ : Finset (Fin 7)) ∈ J := hc0.mp h1
      -- Every 5-set E containing i that contains >= 2 sets of Q is their union, hence in J!
      let F5 := ((univ : Finset (Fin 7)).powersetCard 5).filter (fun E => i ∈ E)
      have hF5_card : F5.card = 15 := by
        have hbij : F5.image (·.erase i) = ((univ : Finset (Fin 7)).erase i).powersetCard 4 := by
          ext B; simp only [F5, mem_image, mem_filter, mem_powersetCard, subset_univ, true_and]
          constructor
          · rintro ⟨E, ⟨hE5, hiE⟩, rfl⟩
            exact ⟨fun y hy => mem_erase.mpr ⟨(mem_erase.mp hy).1, mem_univ _⟩, by rw [card_erase_of_mem hiE, hE5]⟩
          · rintro ⟨hBsub, hB4⟩
            have hiB : i ∉ B := fun h => (mem_erase.mp (hBsub h)).1 rfl
            exact ⟨insert i B, ⟨by rw [card_insert_of_notMem hiB, hB4], mem_insert_self _ _⟩, erase_insert hiB⟩
        have hinj : Set.InjOn (·.erase i) (F5 : Set (Finset (Fin 7))) := fun E1 h1 E2 h2 heq => by
          dsimp only at heq
          rw [← insert_erase (mem_filter.mp h1).2, ← insert_erase (mem_filter.mp h2).2, heq]
        rw [← card_image_of_injOn hinj, hbij, card_powersetCard, card_erase_of_mem (mem_univ i),
            card_univ, Fintype.card_fin]; decide
      let nE (E : Finset (Fin 7)) : ℕ := (Q.filter (fun C => C ⊆ E)).card
      have hsum_nE : ∑ E ∈ F5, nE E = 30 := by
        have hswap : ∑ E ∈ F5, nE E = ∑ C ∈ Q, (F5.filter (fun E => C ⊆ E)).card := by
          unfold nE; simp only [card_eq_sum_ones, sum_filter]; exact sum_comm
        rw [hswap]
        have hper (C : Finset (Fin 7)) (hC : C ∈ Q) :
            (F5.filter (fun E => C ⊆ E)).card = if i ∈ C then 3 else 1 := by
          have hC4 := (mem_powersetCard.mp (hQ.1 hC)).2
          by_cases hiC : i ∈ C
          · simp only [hiC, ite_true]
            have hbij : (univ \ C).image (fun y => insert y C) = F5.filter (fun E => C ⊆ E) := by
              ext E; simp only [F5, mem_image, mem_sdiff, mem_univ, true_and, mem_filter, mem_powersetCard]
              constructor
              · rintro ⟨y, hyC, rfl⟩
                exact ⟨⟨⟨subset_univ _, by rw [card_insert_of_notMem hyC, hC4]⟩, mem_insert_of_mem hiC⟩, subset_insert y C⟩
              · rintro ⟨⟨⟨_, hE5⟩, _⟩, hCE⟩
                have hd1 : (E \ C).card = 1 := by rw [card_sdiff_sub hCE, hE5, hC4]
                obtain ⟨y, hy⟩ := card_eq_one.mp hd1
                have hyC : y ∉ C := (mem_sdiff.mp (hy ▸ mem_singleton_self y)).2
                have hEq : insert y C = E := by rw [← sdiff_union_of_subset hCE, hy]; rfl
                exact ⟨y, hyC, hEq⟩
            have hinj : Set.InjOn (fun y => insert y C) (↑((univ : Finset (Fin 7)) \ C) : Set (Fin 7)) := by
              intro y1 h1 y2 h2 heq
              dsimp only at heq
              have hy1 : y1 ∉ C := (mem_sdiff.mp (mem_coe.mp h1)).2
              have : y1 ∈ insert y2 C := heq ▸ mem_insert_self y1 C
              rcases mem_insert.mp this with rfl | h
              · rfl
              · exact absurd h hy1
            rw [← hbij, card_image_of_injOn hinj, card_sdiff_sub (subset_univ C), card_univ, Fintype.card_fin, hC4]
          · simp only [hiC, ite_false]
            have huniq : F5.filter (fun E => C ⊆ E) = {insert i C} := by
              ext E; simp only [F5, mem_filter, mem_powersetCard, subset_univ, true_and, mem_singleton]
              constructor
              · rintro ⟨⟨hE5, hiE⟩, hCE⟩
                have hsub : insert i C ⊆ E := insert_subset hiE hCE
                exact (eq_of_subset_of_card_le hsub (by rw [hE5, card_insert_of_notMem hiC, hC4])).symm
              · rintro rfl
                exact ⟨⟨by rw [card_insert_of_notMem hiC, hC4], mem_insert_self _ _⟩, subset_insert i C⟩
            rw [huniq, card_singleton]
        rw [sum_congr rfl hper]
        have hsp : (∑ C ∈ Q, if i ∈ C then (3 : ℕ) else 1) =
            3 * (Q.filter (fun C => i ∈ C)).card + 1 * (Q.filter (fun C => i ∉ C)).card := by
          have h1 : (∑ C ∈ Q, if i ∈ C then (3 : ℕ) else 1) =
              (∑ C ∈ Q, if i ∈ C then 3 else 0) + (∑ C ∈ Q, if i ∉ C then 1 else 0) := by
            rw [← sum_add_distrib]; apply sum_congr rfl; intro C _
            by_cases hiC : i ∈ C <;> simp [hiC]
          rw [h1, ← sum_filter, ← sum_filter, sum_const, sum_const, nat_smul_eq_mul, nat_smul_eq_mul, mul_comm _ 3, mul_comm _ 1]
        rw [hsp, hQ.2.2 i, reg14_avoid_six Q hQ i]
      let P := F5.filter (fun E => 2 ≤ nE E)
      have hP_sub : P ⊆ J.filter (fun A => A.card = 5 ∧ i ∈ A) := by
        intro E hE
        obtain ⟨hEF5, h2⟩ := mem_filter.mp hE
        obtain ⟨hE5, hiE⟩ := mem_filter.mp hEF5
        have hEc := (mem_powersetCard.mp hE5).2
        obtain ⟨C1, hC1, C2, hC2, hne⟩ := one_lt_card.mp (show 1 < (Q.filter (fun C => C ⊆ E)).card by unfold nE at h2; omega)
        obtain ⟨hC1Q, hC1E⟩ := mem_filter.mp hC1
        obtain ⟨hC2Q, hC2E⟩ := mem_filter.mp hC2
        have hC1_4 := (mem_powersetCard.mp (hQ.1 hC1Q)).2
        have hC2_4 := (mem_powersetCard.mp (hQ.1 hC2Q)).2
        have hC1J : C1 ∈ J := by have h := hJst ∅ hEmpty C1 hC1Q; rwa [empty_union] at h
        have hC2J : C2 ∈ J := by have h := hJst ∅ hEmpty C2 hC2Q; rwa [empty_union] at h
        have hUsub : C1 ∪ C2 ⊆ E := union_subset hC1E hC2E
        have hUgt4 : 4 < (C1 ∪ C2).card := by
          by_contra! hle
          have heq1 : C1 = C1 ∪ C2 := eq_of_subset_of_card_le subset_union_left (by omega)
          have heq2 : C2 = C1 ∪ C2 := eq_of_subset_of_card_le subset_union_right (by omega)
          exact hne (heq1.trans heq2.symm)
        have hUeq : C1 ∪ C2 = E := eq_of_subset_of_card_le hUsub (by omega)
        exact mem_filter.mpr ⟨hUeq ▸ hJcl C1 hC1J C2 hC2J, hEc, hiE⟩
      have hle_sum : ∑ E ∈ F5, nE E ≤ 5 * P.card + (15 - P.card) := by
        have hbound : ∑ E ∈ F5, nE E ≤ ∑ E ∈ F5, (1 + if 2 ≤ nE E then 4 else 0) := by
          apply sum_le_sum; intro E hE
          have hE5 := (mem_powersetCard.mp (mem_filter.mp hE).1).2
          have hle5 : nE E ≤ 5 := by
            have hsub : Q.filter (fun C => C ⊆ E) ⊆ E.powersetCard 4 := fun C hC =>
              mem_powersetCard.mpr ⟨(mem_filter.mp hC).2, (mem_powersetCard.mp (hQ.1 (mem_filter.mp hC).1)).2⟩
            calc nE E ≤ (E.powersetCard 4).card := card_le_card hsub
              _ = 5 := by rw [card_powersetCard, hE5]; decide
          by_cases h2 : 2 ≤ nE E <;> simp [h2] <;> omega
        rw [sum_add_distrib, sum_const, nat_smul_eq_mul, mul_one, hF5_card, ← sum_filter, sum_const,
            nat_smul_eq_mul, mul_comm _ 4] at hbound
        have hPle : P.card ≤ 15 := hF5_card ▸ card_le_card (filter_subset _ _)
        dsimp only [P] at hPle ⊢
        omega
      have hP4 : 4 ≤ P.card := by omega
      exact hP4.trans (card_le_card hP_sub)
  · -- xy45
    intro i j hne hj
    rw [hC45XY i j]
    have hjJ : ({j} : Finset (Fin 7)) ∈ J := (hSing j).mpr hj
    have hinj : Set.InjOn (fun C => insert j C) ((Q.filter (fun C => i ∈ C)) : Set (Finset (Fin 7))) := by
      intro C1 h1 C2 h2 heq
      dsimp only at heq
      have hC1_4 := (mem_powersetCard.mp (hQ.1 (mem_filter.mp h1).1)).2
      have hC2_4 := (mem_powersetCard.mp (hQ.1 (mem_filter.mp h2).1)).2
      by_cases hj1 : j ∈ C1 <;> by_cases hj2 : j ∈ C2
      · rw [insert_eq_of_mem hj1, insert_eq_of_mem hj2] at heq; exact heq
      · have hc1 : (insert j C1).card = 4 := by rw [insert_eq_of_mem hj1, hC1_4]
        have hc2 : (insert j C2).card = 5 := by rw [card_insert_of_notMem hj2, hC2_4]
        rw [heq] at hc1; omega
      · have hc1 : (insert j C1).card = 5 := by rw [card_insert_of_notMem hj1, hC1_4]
        have hc2 : (insert j C2).card = 4 := by rw [insert_eq_of_mem hj2, hC2_4]
        rw [heq] at hc1; omega
      · have := congrArg (·.erase j) heq
        rwa [erase_insert hj1, erase_insert hj2] at this
    have hsub : (Q.filter (fun C => i ∈ C)).image (fun C => insert j C) ⊆
        J.filter (fun A => (A.card = 4 ∨ A.card = 5) ∧ i ∈ A ∧ j ∈ A) := by
      intro A hA
      obtain ⟨C, hC, rfl⟩ := mem_image.mp hA
      obtain ⟨hCQ, hiC⟩ := mem_filter.mp hC
      have hAJ : insert j C ∈ J := by have h := hJst {j} hjJ C hCQ; rwa [singleton_union] at h
      have hC4 := (mem_powersetCard.mp (hQ.1 hCQ)).2
      have hsz : (insert j C).card = 4 ∨ (insert j C).card = 5 := by
        by_cases hjC : j ∈ C
        · left; rw [insert_eq_of_mem hjC, hC4]
        · right; rw [card_insert_of_notMem hjC, hC4]
      exact mem_filter.mpr ⟨hAJ, hsz, mem_insert_of_mem hiC, mem_insert_self _ _⟩
    calc 8 = (Q.filter (fun C => i ∈ C)).card := (hQ.2.2 i).symm
      _ = ((Q.filter (fun C => i ∈ C)).image (fun C => insert j C)).card := (card_image_of_injOn hinj).symm
      _ ≤ _ := card_le_card hsub
  · -- nxy45
    intro i j hne hj
    rw [hC45NXY i j]
    have hjJ : ({j} : Finset (Fin 7)) ∈ J := (hSing j).mpr hj
    have hinj : Set.InjOn (fun C => insert j C) ((Q.filter (fun C => i ∉ C)) : Set (Finset (Fin 7))) := by
      intro C1 h1 C2 h2 heq
      dsimp only at heq
      have hC1_4 := (mem_powersetCard.mp (hQ.1 (mem_filter.mp h1).1)).2
      have hC2_4 := (mem_powersetCard.mp (hQ.1 (mem_filter.mp h2).1)).2
      by_cases hj1 : j ∈ C1 <;> by_cases hj2 : j ∈ C2
      · rw [insert_eq_of_mem hj1, insert_eq_of_mem hj2] at heq; exact heq
      · have hc1 : (insert j C1).card = 4 := by rw [insert_eq_of_mem hj1, hC1_4]
        have hc2 : (insert j C2).card = 5 := by rw [card_insert_of_notMem hj2, hC2_4]
        rw [heq] at hc1; omega
      · have hc1 : (insert j C1).card = 5 := by rw [card_insert_of_notMem hj1, hC1_4]
        have hc2 : (insert j C2).card = 4 := by rw [insert_eq_of_mem hj2, hC2_4]
        rw [heq] at hc1; omega
      · have := congrArg (·.erase j) heq
        rwa [erase_insert hj1, erase_insert hj2] at this
    have hsub : (Q.filter (fun C => i ∉ C)).image (fun C => insert j C) ⊆
        J.filter (fun A => (A.card = 4 ∨ A.card = 5) ∧ i ∉ A ∧ j ∈ A) := by
      intro A hA
      obtain ⟨C, hC, rfl⟩ := mem_image.mp hA
      obtain ⟨hCQ, hiC⟩ := mem_filter.mp hC
      have hAJ : insert j C ∈ J := by have h := hJst {j} hjJ C hCQ; rwa [singleton_union] at h
      have hC4 := (mem_powersetCard.mp (hQ.1 hCQ)).2
      have hsz : (insert j C).card = 4 ∨ (insert j C).card = 5 := by
        by_cases hjC : j ∈ C
        · left; rw [insert_eq_of_mem hjC, hC4]
        · right; rw [card_insert_of_notMem hjC, hC4]
      have hiA : i ∉ insert j C := by
        simp only [mem_insert, not_or]; exact ⟨hne, hiC⟩
      exact mem_filter.mpr ⟨hAJ, hsz, hiA, mem_insert_self _ _⟩
    calc 6 = (Q.filter (fun C => i ∉ C)).card := (reg14_avoid_six Q hQ i).symm
      _ = ((Q.filter (fun C => i ∉ C)).image (fun C => insert j C)).card := (card_image_of_injOn hinj).symm
      _ ≤ _ := card_le_card hsub
  · -- c4xy
    intro i j _ hij
    rw [hC4XY i j]
    have hsub : Q.filter (fun C => i ∈ C ∧ j ∈ C) ⊆ J.filter (fun A => A.card = 4 ∧ i ∈ A ∧ j ∈ A) := by
      intro C hC
      obtain ⟨hCQ, hiC, hjC⟩ := mem_filter.mp hC
      have hCJ : C ∈ J := by
        rcases hij with h1 | hi | hj
        · have h := hJst ∅ (hc0.mp h1) C hCQ; rwa [empty_union] at h
        · have h := hJst {i} ((hSing i).mpr hi) C hCQ
          rwa [union_eq_right.mpr (singleton_subset_iff.mpr hiC)] at h
        · have h := hJst {j} ((hSing j).mpr hj) C hCQ
          rwa [union_eq_right.mpr (singleton_subset_iff.mpr hjC)] at h
      exact mem_filter.mpr ⟨hCJ, (mem_powersetCard.mp (hQ.1 hCQ)).2, hiC, hjC⟩
    exact (reg14_pair_common Q hQ i j).trans (card_le_card hsub)

/-- Predicate for encoded regular 14-on-7 configurations aligned to (c0, k). -/
private def Reg14AlignedPred (c0 k : ℕ) (S : Finset ℕ) : Prop :=
  ∃ Q J : Finset (Finset (Fin 7)),
    Reg14Seeds Q ∧
    (∀ A ∈ J, ∀ B ∈ J, A ∪ B ∈ J) ∧
    (∀ A ∈ J, ∀ C ∈ Q, A ∪ C ∈ J) ∧
    (c0 = 1 ↔ (∅ : Finset (Fin 7)) ∈ J) ∧
    (∀ i : Fin 7, ({i} : Finset (Fin 7)) ∈ J ↔ i.val < k) ∧
    (∀ B : Finset (Fin 7), 6 ≤ B.card → B ∈ J) ∧
    J.image encodeSubset7 = S

private theorem reg14AlignedPred_hyp (c0 k : ℕ) (S : Finset ℕ) (hP : Reg14AlignedPred c0 k S) :
    Reg14MaskHyp c0 k S := by
  obtain ⟨Q, J, hQ, hcl, hst, hc0, hsing, _, rfl⟩ := hP
  exact reg14_maskHyp_of_regular Q J c0 k hQ hcl hst hc0 hsing

private theorem reg14AlignedPred_sym (c0 k : ℕ) (S : Finset ℕ) (p : Equiv.Perm (Fin 7))
    (hp : ∀ i : Fin 7, (p i).val < k ↔ i.val < k)
    (hP : Reg14AlignedPred c0 k S) :
    Reg14AlignedPred c0 k (S.image (maskPerm7 p)) ∧
    ((∑ a ∈ S.image (maskPerm7 p), reg14OrdScore a) = ∑ a ∈ S, reg14OrdScore a) ∧
    ((∑ a ∈ S.image (maskPerm7 p), reg14IntScore a) = ∑ a ∈ S, reg14IntScore a) := by
  classical
  obtain ⟨Q, J, hQ, hcl, hst, hc0, hsing, htop6, rfl⟩ := hP
  let mapP (A : Finset (Fin 7)) : Finset (Fin 7) := A.map p.toEmbedding
  have mapP_inj : Function.Injective mapP := map_injective p.toEmbedding
  have mapP_union (A B : Finset (Fin 7)) : mapP (A ∪ B) = mapP A ∪ mapP B := Finset.map_union A B
  let Q' := Q.image mapP
  let J' := J.image mapP
  have hQ' : Reg14Seeds Q' := by
    refine ⟨?_, ?_, ?_⟩
    · intro C hC
      obtain ⟨A, hAQ, rfl⟩ := mem_image.mp hC
      exact mem_powersetCard.mpr ⟨subset_univ _, by rw [card_map, (mem_powersetCard.mp (hQ.1 hAQ)).2]⟩
    · rw [card_image_of_injective _ mapP_inj, hQ.2.1]
    · intro x
      have heq : Q'.filter (fun C => x ∈ C) = (Q.filter (fun A => p.symm x ∈ A)).image mapP := by
        ext C
        simp only [Q', mem_filter, mem_image]
        constructor
        · rintro ⟨⟨A, hAQ, rfl⟩, hxC⟩
          obtain ⟨y, hyA, hyx⟩ := mem_map.mp hxC
          have : p.symm x = y := by rw [← hyx]; exact p.symm_apply_apply y
          exact ⟨A, ⟨hAQ, this ▸ hyA⟩, rfl⟩
        · rintro ⟨A, ⟨hAQ, hpxA⟩, rfl⟩
          exact ⟨⟨A, hAQ, rfl⟩, mem_map.mpr ⟨p.symm x, hpxA, p.apply_symm_apply x⟩⟩
      rw [heq, card_image_of_injective _ mapP_inj, hQ.2.2 (p.symm x)]
  have hcl' : ∀ A ∈ J', ∀ B ∈ J', A ∪ B ∈ J' := by
    intro A hA B hB
    obtain ⟨A0, hA0, rfl⟩ := mem_image.mp hA
    obtain ⟨B0, hB0, rfl⟩ := mem_image.mp hB
    rw [← mapP_union]; exact mem_image_of_mem mapP (hcl A0 hA0 B0 hB0)
  have hst' : ∀ A ∈ J', ∀ C ∈ Q', A ∪ C ∈ J' := by
    intro A hA C hC
    obtain ⟨A0, hA0, rfl⟩ := mem_image.mp hA
    obtain ⟨C0, hC0, rfl⟩ := mem_image.mp hC
    rw [← mapP_union]; exact mem_image_of_mem mapP (hst A0 hA0 C0 hC0)
  have hc0' : c0 = 1 ↔ (∅ : Finset (Fin 7)) ∈ J' := by
    rw [hc0]
    constructor
    · intro h; exact (show mapP ∅ = ∅ by simp [mapP]) ▸ mem_image_of_mem mapP h
    · intro h
      obtain ⟨A0, hA0, hA0e⟩ := mem_image.mp h
      have : A0 = ∅ := by
        apply eq_empty_of_forall_notMem; intro x hx
        have : p x ∈ mapP A0 := mem_map.mpr ⟨x, hx, rfl⟩
        rw [hA0e] at this; exact notMem_empty _ this
      exact this ▸ hA0
  have hsing' : ∀ i : Fin 7, ({i} : Finset (Fin 7)) ∈ J' ↔ i.val < k := by
    intro i
    have hpi : (p.symm i).val < k ↔ i.val < k := by
      have := hp (p.symm i); simpa using this.symm
    rw [← hpi, ← hsing (p.symm i)]
    constructor
    · intro h
      obtain ⟨A0, hA0, hA0e⟩ := mem_image.mp h
      have heq : mapP {p.symm i} = {i} := by simp [mapP]
      have : A0 = {p.symm i} := mapP_inj (hA0e.trans heq.symm)
      exact this ▸ hA0
    · intro h
      have heq : mapP {p.symm i} = {i} := by simp [mapP]
      exact heq ▸ mem_image_of_mem mapP h
  have htop6' : ∀ B : Finset (Fin 7), 6 ≤ B.card → B ∈ J' := by
    intro B hB6
    let B0 := B.map p.symm.toEmbedding
    have hB06 : 6 ≤ B0.card := by rw [card_map]; exact hB6
    have heq : mapP B0 = B := by
      ext x; simp only [mapP, B0, mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
      · intro hx; exact ⟨p.symm x, ⟨x, hx, rfl⟩, p.apply_symm_apply x⟩
    exact heq ▸ mem_image_of_mem mapP (htop6 B0 hB06)
  have himg : J'.image encodeSubset7 = (J.image encodeSubset7).image (maskPerm7 p) := by
    ext a
    simp only [J', mem_image]
    constructor
    · rintro ⟨_, ⟨A, hAJ, rfl⟩, rfl⟩
      refine ⟨encodeSubset7 A, ⟨A, hAJ, rfl⟩, ?_⟩
      unfold maskPerm7; rw [decodeSubset_encodeSubset7]
    · rintro ⟨_, ⟨A, hAJ, rfl⟩, rfl⟩
      refine ⟨mapP A, ⟨A, hAJ, rfl⟩, ?_⟩
      unfold maskPerm7; rw [decodeSubset_encodeSubset7]
  have hsub : J.image encodeSubset7 ⊆ range 128 :=
    (reg14_maskHyp_of_regular Q J c0 k hQ hcl hst hc0 hsing).sub
  have hinj : Set.InjOn (maskPerm7 p) ((J.image encodeSubset7) : Set ℕ) :=
    (maskPerm7_injOn p).mono (fun x hx => hsub hx)
  refine ⟨⟨Q', J', hQ', hcl', hst', hc0', hsing', htop6', himg⟩, ?_, ?_⟩
  · rw [sum_image hinj]
    apply sum_congr rfl; intro a ha
    unfold reg14OrdScore; rw [pop7_maskPerm7 p a (mem_range.mp (hsub ha))]
  · rw [sum_image hinj]
    apply sum_congr rfl; intro a ha
    unfold reg14IntScore; rw [pop7_maskPerm7 p a (mem_range.mp (hsub ha))]

private theorem reg14AlignedPred_yes_mem (c0 k : ℕ) (S : Finset ℕ) (hP : Reg14AlignedPred c0 k S)
    (a : ℕ) (ha : a < 128)
    (hcond : (a = 0 ∧ c0 = 1) ∨ 6 ≤ pop7 a ∨ (a ≠ 0 ∧ ∀ i : Fin 7, a.testBit i.val = true → i.val < k)) :
    a ∈ S := by
  classical
  obtain ⟨Q, J, _, hcl, _, hc0, hsing, htop6, rfl⟩ := hP
  have hdec_in : decodeSubset 7 a ∈ J := by
    rcases hcond with ⟨rfl, hc1⟩ | h6 | ⟨hne, hall⟩
    · have : decodeSubset 7 0 = ∅ := by decide
      rw [this]; exact hc0.mp hc1
    · apply htop6; rw [← pop7_eq_card a (mem_range.mpr ha)]; exact h6
    · have hne' : (decodeSubset 7 a).Nonempty := by
        by_contra! hemp
        have h0 : decodeSubset 7 a = decodeSubset 7 0 := by
          rw [hemp]; decide
        exact hne (decodeSubset_inj_below 7 ha (by decide) h0)
      have hall' : ∀ i ∈ decodeSubset 7 a, ({i} : Finset (Fin 7)) ∈ J := fun i hi =>
        (hsing i).mpr (hall i (by simpa [decodeSubset] using hi))
      have hind : ∀ T : Finset (Fin 7), T.Nonempty → (∀ i ∈ T, ({i} : Finset (Fin 7)) ∈ J) → T ∈ J := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro h; exact absurd h not_nonempty_empty
        | insert x R hx ih =>
          intro _ hR
          by_cases hRe : R.Nonempty
          · have h1 : ({x} : Finset (Fin 7)) ∈ J := hR x (mem_insert_self _ _)
            have h2 : R ∈ J := ih hRe (fun y hy => hR y (mem_insert_of_mem hy))
            have heq : insert x R = {x} ∪ R := by ext z; simp
            rw [heq]; exact hcl _ h1 _ h2
          · rw [not_nonempty_iff_eq_empty.mp hRe]
            exact hR x (mem_insert_self _ _)
      exact hind (decodeSubset 7 a) hne' hall'
  have henc : encodeSubset7 (decodeSubset 7 a) = a := encodeSubset7_decodeSubset a ha
  exact henc ▸ mem_image_of_mem encodeSubset7 hdec_in

private theorem reg14AlignedPred_no_mem (c0 k : ℕ) (S : Finset ℕ) (hP : Reg14AlignedPred c0 k S)
    (a : ℕ) (ha : a < 128)
    (hcond : (a = 0 ∧ c0 ≠ 1) ∨ (pop7 a = 1 ∧ ∃ i : Fin 7, a.testBit i.val = true ∧ k ≤ i.val)) :
    a ∉ S := by
  obtain ⟨_, J, _, _, _, hc0, hsing, _, rfl⟩ := hP
  intro hm
  obtain ⟨A, hAJ, hAe⟩ := mem_image.mp hm
  have hAeq : A = decodeSubset 7 a := by rw [← hAe, decodeSubset_encodeSubset7]
  rcases hcond with ⟨rfl, hne1⟩ | ⟨hp1, i, hbit, hik⟩
  · have : decodeSubset 7 0 = ∅ := by decide
    rw [hAeq, this] at hAJ
    exact hne1 (hc0.mpr hAJ)
  · have hc1 : A.card = 1 := by rw [hAeq, ← pop7_eq_card a (mem_range.mpr ha), hp1]
    have hiA : i ∈ A := by rw [hAeq]; simpa [decodeSubset] using hbit
    obtain ⟨j, rfl⟩ := card_eq_one.mp hc1
    have hij : i = j := mem_singleton.mp hiA
    subst hij
    have hlt := (hsing i).mp hAJ
    omega

private theorem reg14AlignedPred_yes0_of_decide (c0 k : ℕ) (Y : Finset ℕ)
    (hchk : ∀ a ∈ Y, a < 128 ∧ ((a = 0 ∧ c0 = 1) ∨ 6 ≤ pop7 a ∨ (a ≠ 0 ∧ ∀ i : Fin 7, a.testBit i.val = true → i.val < k)))
    (S : Finset ℕ) (hP : Reg14AlignedPred c0 k S) :
    Y ⊆ S := fun a ha =>
  reg14AlignedPred_yes_mem c0 k S hP a (hchk a ha).1 (hchk a ha).2

private theorem reg14AlignedPred_no0_of_decide (c0 k : ℕ) (N0 : Finset ℕ)
    (hchk : ∀ a ∈ N0, a < 128 ∧ ((a = 0 ∧ c0 ≠ 1) ∨ (pop7 a = 1 ∧ ∃ i : Fin 7, a.testBit i.val = true ∧ k ≤ i.val)))
    (S : Finset ℕ) (hP : Reg14AlignedPred c0 k S) :
    Disjoint N0 S :=
  disjoint_left.mpr (fun a ha => reg14AlignedPred_no_mem c0 k S hP a (hchk a ha).1 (hchk a ha).2)

private theorem reg14_aligned_scores (Q J : Finset (Finset (Fin 7))) (k : ℕ) (hk : k ≤ 7)
    (hQ : Reg14Seeds Q)
    (hJcl : ∀ A ∈ J, ∀ B ∈ J, A ∪ B ∈ J)
    (hJst : ∀ A ∈ J, ∀ C ∈ Q, A ∪ C ∈ J)
    (hSing : ∀ i : Fin 7, ({i} : Finset (Fin 7)) ∈ J ↔ i.val < k)
    (hTop6 : ∀ B : Finset (Fin 7), 6 ≤ B.card → B ∈ J) :
    (0 ≤ ∑ A ∈ J, maskWeightedIntrinsic (fun _ => 1) A) ∧
    (0 ≤ ∑ A ∈ J, maskWeightedOrdinary (fun _ => 1) A) := by
  classical
  have enc_inj : Function.Injective encodeSubset7 :=
    fun A B h => by rw [← decodeSubset_encodeSubset7 A, ← decodeSubset_encodeSubset7 B, h]
  have enc_lt (A : Finset (Fin 7)) : encodeSubset7 A < 128 := by
    have h1 : encodeSubset7 A ≤ encodeSubset7 univ := sum_le_sum_of_subset (subset_univ _)
    have h2 : encodeSubset7 (univ : Finset (Fin 7)) = 127 := by decide
    omega
  have hsum_ord : (∑ A ∈ J, maskWeightedOrdinary (fun _ => 1) A) =
      ∑ a ∈ J.image encodeSubset7, reg14OrdScore a := by
    rw [sum_image (fun A _ B _ h => enc_inj h)]
    apply sum_congr rfl; intro A _
    have h := reg14OrdScore_eq (encodeSubset7 A) (mem_range.mpr (enc_lt A))
    rw [decodeSubset_encodeSubset7] at h; exact h.symm
  have hsum_int : (∑ A ∈ J, maskWeightedIntrinsic (fun _ => 1) A) =
      ∑ a ∈ J.image encodeSubset7, reg14IntScore a := by
    rw [sum_image (fun A _ B _ h => enc_inj h)]
    apply sum_congr rfl; intro A _
    have h := reg14IntScore_eq (encodeSubset7 A) (mem_range.mpr (enc_lt A))
    rw [decodeSubset_encodeSubset7] at h; exact h.symm
  by_cases hEmpty : (∅ : Finset (Fin 7)) ∈ J
  · -- c0 = 1
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hP : Reg14AlignedPred 1 0 (J.image encodeSubset7) :=
        ⟨Q, J, hQ, hJcl, hJst, by simp [hEmpty], hSing, hTop6, rfl⟩
      rw [hsum_int, hsum_ord]
      exact ⟨reg14_c1_k0_int (Reg14AlignedPred 1 0) (reg14AlignedPred_hyp 1 0)
          (reg14AlignedPred_yes0_of_decide 1 0 _ (by decide)) (reg14AlignedPred_no0_of_decide 1 0 _ (by decide))
          (fun S p hp h => ⟨(reg14AlignedPred_sym 1 0 S p hp h).1, (reg14AlignedPred_sym 1 0 S p hp h).2.2⟩) _ hP,
        reg14_c1_k0_ord (Reg14AlignedPred 1 0) (reg14AlignedPred_hyp 1 0)
          (reg14AlignedPred_yes0_of_decide 1 0 _ (by decide)) (reg14AlignedPred_no0_of_decide 1 0 _ (by decide))
          (fun S p hp h => ⟨(reg14AlignedPred_sym 1 0 S p hp h).1, (reg14AlignedPred_sym 1 0 S p hp h).2.1⟩) _ hP⟩
    · have hP : Reg14AlignedPred 1 1 (J.image encodeSubset7) :=
        ⟨Q, J, hQ, hJcl, hJst, by simp [hEmpty], hSing, hTop6, rfl⟩
      rw [hsum_int, hsum_ord]
      exact ⟨reg14_c1_k1_int (Reg14AlignedPred 1 1) (reg14AlignedPred_hyp 1 1)
          (reg14AlignedPred_yes0_of_decide 1 1 _ (by decide)) (reg14AlignedPred_no0_of_decide 1 1 _ (by decide))
          (fun S p hp h => ⟨(reg14AlignedPred_sym 1 1 S p hp h).1, (reg14AlignedPred_sym 1 1 S p hp h).2.2⟩) _ hP,
        reg14_c1_k1_ord (Reg14AlignedPred 1 1) (reg14AlignedPred_hyp 1 1)
          (reg14AlignedPred_yes0_of_decide 1 1 _ (by decide)) (reg14AlignedPred_no0_of_decide 1 1 _ (by decide))
          (fun S p hp h => ⟨(reg14AlignedPred_sym 1 1 S p hp h).1, (reg14AlignedPred_sym 1 1 S p hp h).2.1⟩) _ hP⟩
    · have hP : Reg14AlignedPred 1 2 (J.image encodeSubset7) :=
        ⟨Q, J, hQ, hJcl, hJst, by simp [hEmpty], hSing, hTop6, rfl⟩
      rw [hsum_int, hsum_ord]
      exact ⟨reg14_c1_k2_int (Reg14AlignedPred 1 2) (reg14AlignedPred_hyp 1 2)
          (reg14AlignedPred_yes0_of_decide 1 2 _ (by decide)) (reg14AlignedPred_no0_of_decide 1 2 _ (by decide))
          (fun S p hp h => ⟨(reg14AlignedPred_sym 1 2 S p hp h).1, (reg14AlignedPred_sym 1 2 S p hp h).2.2⟩) _ hP,
        reg14_c1_k2_ord (Reg14AlignedPred 1 2) (reg14AlignedPred_hyp 1 2)
          (reg14AlignedPred_yes0_of_decide 1 2 _ (by decide)) (reg14AlignedPred_no0_of_decide 1 2 _ (by decide))
          (fun S p hp h => ⟨(reg14AlignedPred_sym 1 2 S p hp h).1, (reg14AlignedPred_sym 1 2 S p hp h).2.1⟩) _ hP⟩
    · have hP : Reg14AlignedPred 1 3 (J.image encodeSubset7) :=
        ⟨Q, J, hQ, hJcl, hJst, by simp [hEmpty], hSing, hTop6, rfl⟩
      rw [hsum_int, hsum_ord]
      exact ⟨reg14_c1_k3_int (Reg14AlignedPred 1 3) (reg14AlignedPred_hyp 1 3)
          (reg14AlignedPred_yes0_of_decide 1 3 _ (by decide)) (reg14AlignedPred_no0_of_decide 1 3 _ (by decide))
          (fun S p hp h => ⟨(reg14AlignedPred_sym 1 3 S p hp h).1, (reg14AlignedPred_sym 1 3 S p hp h).2.2⟩) _ hP,
        reg14_c1_k3_ord (Reg14AlignedPred 1 3) (reg14AlignedPred_hyp 1 3)
          (reg14AlignedPred_yes0_of_decide 1 3 _ (by decide)) (reg14AlignedPred_no0_of_decide 1 3 _ (by decide))
          (fun S p hp h => ⟨(reg14AlignedPred_sym 1 3 S p hp h).1, (reg14AlignedPred_sym 1 3 S p hp h).2.1⟩) _ hP⟩
    · have hP : Reg14AlignedPred 1 4 (J.image encodeSubset7) :=
        ⟨Q, J, hQ, hJcl, hJst, by simp [hEmpty], hSing, hTop6, rfl⟩
      rw [hsum_int, hsum_ord]
      exact ⟨reg14_c1_k4_int (Reg14AlignedPred 1 4) (reg14AlignedPred_hyp 1 4)
          (reg14AlignedPred_yes0_of_decide 1 4 _ (by decide)) (reg14AlignedPred_no0_of_decide 1 4 _ (by decide))
          (fun S p hp h => ⟨(reg14AlignedPred_sym 1 4 S p hp h).1, (reg14AlignedPred_sym 1 4 S p hp h).2.2⟩) _ hP,
        reg14_c1_k4_ord (Reg14AlignedPred 1 4) (reg14AlignedPred_hyp 1 4)
          (reg14AlignedPred_yes0_of_decide 1 4 _ (by decide)) (reg14AlignedPred_no0_of_decide 1 4 _ (by decide))
          (fun S p hp h => ⟨(reg14AlignedPred_sym 1 4 S p hp h).1, (reg14AlignedPred_sym 1 4 S p hp h).2.1⟩) _ hP⟩
    · have hP : Reg14AlignedPred 1 5 (J.image encodeSubset7) :=
        ⟨Q, J, hQ, hJcl, hJst, by simp [hEmpty], hSing, hTop6, rfl⟩
      rw [hsum_int, hsum_ord]
      exact ⟨reg14_c1_k5_int (Reg14AlignedPred 1 5) (reg14AlignedPred_hyp 1 5)
          (reg14AlignedPred_yes0_of_decide 1 5 _ (by decide)) (reg14AlignedPred_no0_of_decide 1 5 _ (by decide))
          (fun S p hp h => ⟨(reg14AlignedPred_sym 1 5 S p hp h).1, (reg14AlignedPred_sym 1 5 S p hp h).2.2⟩) _ hP,
        reg14_c1_k5_ord (Reg14AlignedPred 1 5) (reg14AlignedPred_hyp 1 5)
          (reg14AlignedPred_yes0_of_decide 1 5 _ (by decide)) (reg14AlignedPred_no0_of_decide 1 5 _ (by decide))
          (fun S p hp h => ⟨(reg14AlignedPred_sym 1 5 S p hp h).1, (reg14AlignedPred_sym 1 5 S p hp h).2.1⟩) _ hP⟩
    · -- c0 = 1, k = 6: algebraic Kruskal-Katona proof!
      have hFour6 : 8 ≤ (J.filter (fun A => A.card = 4 ∧ (6 : Fin 7) ∈ A)).card := by
        have hsub : Q.filter (fun C => (6 : Fin 7) ∈ C) ⊆ J.filter (fun A => A.card = 4 ∧ (6 : Fin 7) ∈ A) := by
          intro C hC
          obtain ⟨hCQ, h6C⟩ := mem_filter.mp hC
          have hCJ : C ∈ J := by have h := hJst ∅ hEmpty C hCQ; rwa [empty_union] at h
          exact mem_filter.mpr ⟨hCJ, (mem_powersetCard.mp (hQ.1 hCQ)).2, h6C⟩
        calc 8 = (Q.filter (fun C => (6 : Fin 7) ∈ C)).card := (hQ.2.2 6).symm
          _ ≤ _ := card_le_card hsub
      exact reg14_c0_1_k6_law J hJcl hEmpty (fun i hi => (hSing i).mpr hi)
        (fun h => by have := (hSing 6).mp h; omega) hTop6 hFour6
    · -- c0 = 1, k = 7: full Boolean cube!
      have hfull : J = (univ : Finset (Fin 7)).powerset := by
        ext A; simp only [mem_powerset, subset_univ, iff_true]
        induction A using Finset.induction_on with
        | empty => exact hEmpty
        | insert x R _ ih =>
          have heq : insert x R = {x} ∪ R := by ext z; simp
          rw [heq]; exact hJcl _ ((hSing x).mpr x.isLt) _ ih
      rw [hfull]; decide
  · -- c0 = 0
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hP : Reg14AlignedPred 0 0 (J.image encodeSubset7) :=
        ⟨Q, J, hQ, hJcl, hJst, by simp [hEmpty], hSing, hTop6, rfl⟩
      rw [hsum_int, hsum_ord]
      exact ⟨reg14_c0_k0_int (Reg14AlignedPred 0 0) (reg14AlignedPred_hyp 0 0)
          (reg14AlignedPred_yes0_of_decide 0 0 _ (by decide)) (reg14AlignedPred_no0_of_decide 0 0 _ (by decide))
          (fun S p hp h => ⟨(reg14AlignedPred_sym 0 0 S p hp h).1, (reg14AlignedPred_sym 0 0 S p hp h).2.2⟩) _ hP,
        reg14_c0_k0_ord (Reg14AlignedPred 0 0) (reg14AlignedPred_hyp 0 0)
          (reg14AlignedPred_yes0_of_decide 0 0 _ (by decide)) (reg14AlignedPred_no0_of_decide 0 0 _ (by decide))
          (fun S p hp h => ⟨(reg14AlignedPred_sym 0 0 S p hp h).1, (reg14AlignedPred_sym 0 0 S p hp h).2.1⟩) _ hP⟩
    · have hP : Reg14AlignedPred 0 1 (J.image encodeSubset7) :=
        ⟨Q, J, hQ, hJcl, hJst, by simp [hEmpty], hSing, hTop6, rfl⟩
      rw [hsum_int, hsum_ord]
      exact ⟨reg14_c0_k1_int (Reg14AlignedPred 0 1) (reg14AlignedPred_hyp 0 1)
          (reg14AlignedPred_yes0_of_decide 0 1 _ (by decide)) (reg14AlignedPred_no0_of_decide 0 1 _ (by decide))
          (fun S p hp h => ⟨(reg14AlignedPred_sym 0 1 S p hp h).1, (reg14AlignedPred_sym 0 1 S p hp h).2.2⟩) _ hP,
        reg14_c0_k1_ord (Reg14AlignedPred 0 1) (reg14AlignedPred_hyp 0 1)
          (reg14AlignedPred_yes0_of_decide 0 1 _ (by decide)) (reg14AlignedPred_no0_of_decide 0 1 _ (by decide))
          (fun S p hp h => ⟨(reg14AlignedPred_sym 0 1 S p hp h).1, (reg14AlignedPred_sym 0 1 S p hp h).2.1⟩) _ hP⟩
    · have hP : Reg14AlignedPred 0 2 (J.image encodeSubset7) :=
        ⟨Q, J, hQ, hJcl, hJst, by simp [hEmpty], hSing, hTop6, rfl⟩
      rw [hsum_int, hsum_ord]
      exact ⟨reg14_c0_k2_int (Reg14AlignedPred 0 2) (reg14AlignedPred_hyp 0 2)
          (reg14AlignedPred_yes0_of_decide 0 2 _ (by decide)) (reg14AlignedPred_no0_of_decide 0 2 _ (by decide))
          (fun S p hp h => ⟨(reg14AlignedPred_sym 0 2 S p hp h).1, (reg14AlignedPred_sym 0 2 S p hp h).2.2⟩) _ hP,
        reg14_c0_k2_ord (Reg14AlignedPred 0 2) (reg14AlignedPred_hyp 0 2)
          (reg14AlignedPred_yes0_of_decide 0 2 _ (by decide)) (reg14AlignedPred_no0_of_decide 0 2 _ (by decide))
          (fun S p hp h => ⟨(reg14AlignedPred_sym 0 2 S p hp h).1, (reg14AlignedPred_sym 0 2 S p hp h).2.1⟩) _ hP⟩
    · have hP : Reg14AlignedPred 0 3 (J.image encodeSubset7) :=
        ⟨Q, J, hQ, hJcl, hJst, by simp [hEmpty], hSing, hTop6, rfl⟩
      rw [hsum_int, hsum_ord]
      exact ⟨reg14_c0_k3_int (Reg14AlignedPred 0 3) (reg14AlignedPred_hyp 0 3)
          (reg14AlignedPred_yes0_of_decide 0 3 _ (by decide)) (reg14AlignedPred_no0_of_decide 0 3 _ (by decide))
          (fun S p hp h => ⟨(reg14AlignedPred_sym 0 3 S p hp h).1, (reg14AlignedPred_sym 0 3 S p hp h).2.2⟩) _ hP,
        reg14_c0_k3_ord (Reg14AlignedPred 0 3) (reg14AlignedPred_hyp 0 3)
          (reg14AlignedPred_yes0_of_decide 0 3 _ (by decide)) (reg14AlignedPred_no0_of_decide 0 3 _ (by decide))
          (fun S p hp h => ⟨(reg14AlignedPred_sym 0 3 S p hp h).1, (reg14AlignedPred_sym 0 3 S p hp h).2.1⟩) _ hP⟩
    · have hP : Reg14AlignedPred 0 4 (J.image encodeSubset7) :=
        ⟨Q, J, hQ, hJcl, hJst, by simp [hEmpty], hSing, hTop6, rfl⟩
      rw [hsum_int, hsum_ord]
      exact ⟨reg14_c0_k4_int (Reg14AlignedPred 0 4) (reg14AlignedPred_hyp 0 4)
          (reg14AlignedPred_yes0_of_decide 0 4 _ (by decide)) (reg14AlignedPred_no0_of_decide 0 4 _ (by decide))
          (fun S p hp h => ⟨(reg14AlignedPred_sym 0 4 S p hp h).1, (reg14AlignedPred_sym 0 4 S p hp h).2.2⟩) _ hP,
        reg14_c0_k4_ord (Reg14AlignedPred 0 4) (reg14AlignedPred_hyp 0 4)
          (reg14AlignedPred_yes0_of_decide 0 4 _ (by decide)) (reg14AlignedPred_no0_of_decide 0 4 _ (by decide))
          (fun S p hp h => ⟨(reg14AlignedPred_sym 0 4 S p hp h).1, (reg14AlignedPred_sym 0 4 S p hp h).2.1⟩) _ hP⟩
    · have hP : Reg14AlignedPred 0 5 (J.image encodeSubset7) :=
        ⟨Q, J, hQ, hJcl, hJst, by simp [hEmpty], hSing, hTop6, rfl⟩
      rw [hsum_int, hsum_ord]
      exact ⟨reg14_c0_k5_int (Reg14AlignedPred 0 5) (reg14AlignedPred_hyp 0 5)
          (reg14AlignedPred_yes0_of_decide 0 5 _ (by decide)) (reg14AlignedPred_no0_of_decide 0 5 _ (by decide))
          (fun S p hp h => ⟨(reg14AlignedPred_sym 0 5 S p hp h).1, (reg14AlignedPred_sym 0 5 S p hp h).2.2⟩) _ hP,
        reg14_c0_k5_ord (Reg14AlignedPred 0 5) (reg14AlignedPred_hyp 0 5)
          (reg14AlignedPred_yes0_of_decide 0 5 _ (by decide)) (reg14AlignedPred_no0_of_decide 0 5 _ (by decide))
          (fun S p hp h => ⟨(reg14AlignedPred_sym 0 5 S p hp h).1, (reg14AlignedPred_sym 0 5 S p hp h).2.1⟩) _ hP⟩
    · have hP : Reg14AlignedPred 0 6 (J.image encodeSubset7) :=
        ⟨Q, J, hQ, hJcl, hJst, by simp [hEmpty], hSing, hTop6, rfl⟩
      rw [hsum_int, hsum_ord]
      exact ⟨reg14_c0_k6_int (Reg14AlignedPred 0 6) (reg14AlignedPred_hyp 0 6)
          (reg14AlignedPred_yes0_of_decide 0 6 _ (by decide)) (reg14AlignedPred_no0_of_decide 0 6 _ (by decide))
          (fun S p hp h => ⟨(reg14AlignedPred_sym 0 6 S p hp h).1, (reg14AlignedPred_sym 0 6 S p hp h).2.2⟩) _ hP,
        reg14_c0_k6_ord (Reg14AlignedPred 0 6) (reg14AlignedPred_hyp 0 6)
          (reg14AlignedPred_yes0_of_decide 0 6 _ (by decide)) (reg14AlignedPred_no0_of_decide 0 6 _ (by decide))
          (fun S p hp h => ⟨(reg14AlignedPred_sym 0 6 S p hp h).1, (reg14AlignedPred_sym 0 6 S p hp h).2.1⟩) _ hP⟩
    · -- c0 = 0, k = 7: all nonempty subsets!
      have hfull : J = (univ : Finset (Fin 7)).powerset.erase ∅ := by
        ext A; simp only [mem_erase, mem_powerset, subset_univ, and_true]
        constructor
        · intro hA h0; subst h0; exact hEmpty hA
        · intro hne
          have hne' : A.Nonempty := nonempty_iff_ne_empty.mpr hne
          have hind : ∀ T : Finset (Fin 7), T.Nonempty → T ∈ J := by
            intro T
            induction T using Finset.induction_on with
            | empty => intro h; exact absurd h not_nonempty_empty
            | insert x R _ ih =>
              intro _
              by_cases hRe : R.Nonempty
              · have heq : insert x R = {x} ∪ R := by ext z; simp
                rw [heq]; exact hJcl _ ((hSing x).mpr x.isLt) _ (ih hRe)
              · rw [not_nonempty_iff_eq_empty.mp hRe]; exact (hSing x).mpr x.isLt
          exact hind A hne'
      rw [hfull]; decide

/-- Complete equal-weight local law for EVERY 8-regular family of 14 four-sets on Fin 7,
proved uniformly without enumerating the 311 isomorphism classes. -/
theorem regular_fourteen_on_seven_local_law
    (Q : Finset (Finset (Fin 7))) (hQ : Reg14Seeds Q)
    (J : Finset (Finset (Fin 7)))
    (hJcl : ∀ A ∈ J, ∀ B ∈ J, A ∪ B ∈ J)
    (hJst : ∀ A ∈ J, ∀ C ∈ Q, A ∪ C ∈ J) :
    (0 ≤ ∑ A ∈ J, maskWeightedIntrinsic (fun _ => 1) A) ∧
    (0 ≤ ∑ A ∈ J, maskWeightedOrdinary (fun _ => 1) A) := by
  classical
  by_cases hJne : J.Nonempty
  · by_cases hCommon : ∃ x₀ : Fin 7, ∀ A ∈ J, x₀ ∈ A
    · exact reg14_nonempty_inter_law Q J hQ hJst hJne hCommon
    · have hCommon' : ∀ y : Fin 7, ∃ A ∈ J, y ∉ A := fun y => by
        by_contra hnone
        exact hCommon ⟨y, fun A hAJ => by by_contra hyA; exact hnone ⟨A, hAJ, hyA⟩⟩
      have hTop6 : ∀ B : Finset (Fin 7), 6 ≤ B.card → B ∈ J := by
        intro B hB6
        have hB7 : B.card ≤ 7 := by simpa using card_le_card (subset_univ B)
        have hcases : B.card = 6 ∨ B.card = 7 := by omega
        rcases hcases with h6 | h7
        · have hc1 : ((univ : Finset (Fin 7)) \ B).card = 1 := by
            rw [card_sdiff_sub (subset_univ B), card_univ, Fintype.card_fin, h6]
          obtain ⟨y, hy⟩ := card_eq_one.mp hc1
          obtain ⟨A, hAJ, hyA⟩ := hCommon' y
          have hAB : A ⊆ B := by
            intro z hz
            by_contra hzB
            have hz1 : z ∈ (univ : Finset (Fin 7)) \ B := mem_sdiff.mpr ⟨mem_univ _, hzB⟩
            rw [hy, mem_singleton] at hz1
            exact hyA (hz1 ▸ hz)
          exact reg14_promote_six Q J hQ hJst A hAJ B hAB hB6
        · obtain ⟨A0, hA0⟩ := hJne
          have hBeq : B = univ := eq_of_subset_of_card_le (subset_univ B) (by simp [h7])
          exact hBeq ▸ reg14_promote_six Q J hQ hJst A0 hA0 univ (subset_univ _) (by decide)
      -- Align the singleton set W = {i | {i} ∈ J} with {i : Fin 7 | i.val < k} via a permutation!
      let W : Finset (Fin 7) := univ.filter (fun i => ({i} : Finset (Fin 7)) ∈ J)
      let k := W.card
      have hk : k ≤ 7 := by simpa [k] using card_le_card (subset_univ W)
      let Target : Finset (Fin 7) := univ.filter (fun i => i.val < k)
      have hTcard : Target.card = k := by
        have heq : Target = (range k).attach.image (fun x => ⟨x.val, by have := mem_range.mp x.property; omega⟩) := by
          ext j; simp only [Target, mem_filter, mem_univ, true_and, mem_image, mem_attach, true_and, Subtype.exists]
          exact ⟨fun hj => ⟨j.val, mem_range.mpr hj, Fin.ext rfl⟩, fun ⟨m, hm, h⟩ => h ▸ mem_range.mp hm⟩
        rw [heq, card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)), card_attach, card_range]
      let Wc := univ \ W
      let Tc := univ \ Target
      have hcW : W.card = Target.card := hTcard.symm
      have hcWc : Wc.card = Tc.card := by
        rw [card_sdiff_sub (subset_univ W), card_sdiff_sub (subset_univ Target), hcW]
      let e1 : ↥W ≃ ↥Target := Fintype.equivOfCardEq (by simpa using hcW)
      let e2 : ↥Wc ≃ ↥Tc := Fintype.equivOfCardEq (by simpa using hcWc)
      let toF (i : Fin 7) : Fin 7 :=
        if h : i ∈ W then (e1 ⟨i, h⟩).val else (e2 ⟨i, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩).val
      let invF (j : Fin 7) : Fin 7 :=
        if h : j ∈ Target then (e1.symm ⟨j, h⟩).val else (e2.symm ⟨j, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩).val
      have hleft : Function.LeftInverse invF toF := by
        intro i; by_cases h : i ∈ W
        · have hp := (e1 ⟨i, h⟩).property
          simp only [toF, invF, h, dite_true, hp]
          exact congrArg Subtype.val (e1.symm_apply_apply _)
        · have hp := (mem_sdiff.mp (e2 ⟨i, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩).property).2
          simp only [toF, invF, h, dite_false, hp]
          exact congrArg Subtype.val (e2.symm_apply_apply _)
      have hright : Function.RightInverse invF toF := by
        intro j; by_cases h : j ∈ Target
        · have hp := (e1.symm ⟨j, h⟩).property
          simp only [invF, toF, h, dite_true, hp]
          exact congrArg Subtype.val (e1.apply_symm_apply _)
        · have hp := (mem_sdiff.mp (e2.symm ⟨j, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩).property).2
          simp only [invF, toF, h, dite_false, hp]
          exact congrArg Subtype.val (e2.apply_symm_apply _)
      let p : Equiv.Perm (Fin 7) := ⟨toF, invF, hleft, hright⟩
      let mapP (A : Finset (Fin 7)) : Finset (Fin 7) := A.map p.toEmbedding
      have mapP_inj : Function.Injective mapP := map_injective p.toEmbedding
      let Q' := Q.image mapP
      let J' := J.image mapP
      have hQ' : Reg14Seeds Q' := by
        refine ⟨?_, ?_, ?_⟩
        · intro C hC
          obtain ⟨A, hAQ, rfl⟩ := mem_image.mp hC
          exact mem_powersetCard.mpr ⟨subset_univ _, by rw [card_map, (mem_powersetCard.mp (hQ.1 hAQ)).2]⟩
        · rw [card_image_of_injective _ mapP_inj, hQ.2.1]
        · intro x
          have heq : Q'.filter (fun C => x ∈ C) = (Q.filter (fun A => p.symm x ∈ A)).image mapP := by
            ext C; simp only [Q', mem_filter, mem_image]
            constructor
            · rintro ⟨⟨A, hAQ, rfl⟩, hxC⟩
              obtain ⟨y, hyA, hyx⟩ := mem_map.mp hxC
              have : p.symm x = y := by rw [← hyx]; exact p.symm_apply_apply y
              exact ⟨A, ⟨hAQ, this ▸ hyA⟩, rfl⟩
            · rintro ⟨A, ⟨hAQ, hpxA⟩, rfl⟩
              exact ⟨⟨A, hAQ, rfl⟩, mem_map.mpr ⟨p.symm x, hpxA, p.apply_symm_apply x⟩⟩
          rw [heq, card_image_of_injective _ mapP_inj, hQ.2.2 (p.symm x)]
      have hJcl' : ∀ A ∈ J', ∀ B ∈ J', A ∪ B ∈ J' := by
        intro A hA B hB
        obtain ⟨A0, hA0, rfl⟩ := mem_image.mp hA
        obtain ⟨B0, hB0, rfl⟩ := mem_image.mp hB
        rw [← map_union]; exact mem_image_of_mem mapP (hJcl A0 hA0 B0 hB0)
      have hJst' : ∀ A ∈ J', ∀ C ∈ Q', A ∪ C ∈ J' := by
        intro A hA C hC
        obtain ⟨A0, hA0, rfl⟩ := mem_image.mp hA
        obtain ⟨C0, hC0, rfl⟩ := mem_image.mp hC
        rw [← map_union]; exact mem_image_of_mem mapP (hJst A0 hA0 C0 hC0)
      have hSing' : ∀ j : Fin 7, ({j} : Finset (Fin 7)) ∈ J' ↔ j.val < k := by
        intro j
        have hmemT : j ∈ Target ↔ j.val < k := by simp [Target]
        rw [← hmemT]
        have hinv : p.symm j ∈ W ↔ j ∈ Target := by
          change invF j ∈ W ↔ j ∈ Target
          by_cases h : j ∈ Target
          · simp [invF, h, (e1.symm ⟨j, h⟩).property]
          · simp [invF, h, (mem_sdiff.mp (e2.symm ⟨j, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩).property).2]
        rw [← hinv]
        simp only [W, mem_filter, mem_univ, true_and]
        constructor
        · intro h
          obtain ⟨A0, hA0, hA0e⟩ := mem_image.mp h
          have heq : mapP {p.symm j} = {j} := by simp [mapP]
          exact (mapP_inj (hA0e.trans heq.symm)) ▸ hA0
        · intro h
          have heq : mapP {p.symm j} = {j} := by simp [mapP]
          exact heq ▸ mem_image_of_mem mapP h
      have hTop6' : ∀ B : Finset (Fin 7), 6 ≤ B.card → B ∈ J' := by
        intro B hB6
        let B0 := B.map p.symm.toEmbedding
        have heq : mapP B0 = B := by
          ext x; simp only [mapP, B0, mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
          · intro hx; exact ⟨p.symm x, ⟨x, hx, rfl⟩, p.apply_symm_apply x⟩
        exact heq ▸ mem_image_of_mem mapP (hTop6 B0 (by rw [card_map]; exact hB6))
      have hRes := reg14_aligned_scores Q' J' k hk hQ' hJcl' hJst' hSing' hTop6'
      have hInt_eq : (∑ A ∈ J', maskWeightedIntrinsic (fun _ => 1) A) =
          ∑ A ∈ J, maskWeightedIntrinsic (fun _ => 1) A := by
        rw [sum_image (fun A _ B _ h => mapP_inj h)]
        apply sum_congr rfl; intro A _
        rw [score_card_formula_int, score_card_formula_int]; simp [mapP]
      have hOrd_eq : (∑ A ∈ J', maskWeightedOrdinary (fun _ => 1) A) =
          ∑ A ∈ J, maskWeightedOrdinary (fun _ => 1) A := by
        rw [sum_image (fun A _ B _ h => mapP_inj h)]
        apply sum_congr rfl; intro A _
        rw [score_card_formula_ord, score_card_formula_ord]; simp [mapP]
      rw [hInt_eq, hOrd_eq] at hRes
      exact hRes
  · have hJ0 : J = ∅ := not_nonempty_iff_eq_empty.mp hJne
    simp [hJ0]

#print axioms regular_fourteen_on_seven_local_law
end UnionClosedBoundary
