import CardinalityEightSixTriples

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem score_on_subset (W A : Finset V) :
    (∑ k ∈ W, contribution k A) =
      ((W ∩ A).card : ℤ) * A.card -
        ((W.card : ℤ) - (W ∩ A).card) * ((A.card : ℤ) + 1) := by
  classical
  rw [← sum_filter_add_sum_filter_not W (fun k => k ∈ A)]
  have hp : ∀ k ∈ W.filter (fun k => k ∈ A), contribution k A = (A.card : ℤ) := by
    intro k hk
    simp [contribution,(mem_filter.mp hk).2]
  have hn : ∀ k ∈ W.filter (fun k => k ∉ A), contribution k A = -(A.card : ℤ) - 1 := by
    intro k hk
    simp [contribution,(mem_filter.mp hk).2]
  have hpos : W.filter (fun k => k ∈ A) = W ∩ A := by ext k; simp
  have hneg : W.filter (fun k => k ∉ A) = W \ A := by ext k; simp
  have hj := card_sdiff_add_card_inter W A
  rw [sum_congr rfl hp,sum_congr rfl hn,hpos,hneg,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hci : ((W \ A).card : ℤ) = W.card - (W ∩ A).card := by omega
  rw [hci]
  ring

/-- When the unique six-set has no seven-set above it, its missing pair
occurs together in every member. Count the exterior members via this pair,
then average over the six-set or choose one member of the pair. -/
theorem cardinalityWeighted_eight_unique_six_no_seven
    (F : Finset (Finset V)) (U C : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hcF : C ∈ F) (hc : C.card = 6)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hunq : ∀ A ∈ F, A.card = 6 → A = C)
    (h7 : ∀ A ∈ F, A.card ≠ 7) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let P := U \ C
  have hcU := hsub C hcF
  have p2 : P.card = 2 := by rw [card_sdiff_of_subset hcU,hU,hc]
  have extUnion (A : Finset V) (hA : A ∈ F) (ha : ¬ A ⊆ C) : C ∪ A = U := by
    have hj := hu C hcF A hA
    have hJU := hsub _ hj
    have hle := card_le_card hJU
    have hgt : 6 < (C ∪ A).card := by
      by_contra h
      have e : C = C ∪ A := eq_of_subset_of_card_le subset_union_left (by omega)
      exact ha (e.symm ▸ subset_union_right)
    have j7 := h7 _ hj
    exact eq_of_subset_of_card_le hJU (by omega)
  have extP (A : Finset V) (hA : A ∈ F) (ha : ¬ A ⊆ C) : P ⊆ A := by
    intro x hx
    obtain ⟨hU',hnC⟩ := mem_sdiff.mp hx
    rw [← extUnion A hA ha] at hU'
    exact (mem_union.mp hU').resolve_left hnC
  have extA (A : Finset V) (hA : A ∈ F) (ha : ¬ A ⊆ C) : A \ C = P := by
    apply le_antisymm
    · exact sdiff_subset_sdiff_left C (hsub A hA)
    · intro x hx
      exact mem_sdiff.mpr ⟨extP A hA ha hx,(mem_sdiff.mp hx).2⟩
  have extInter (A : Finset V) (hA : A ∈ F) (ha : ¬ A ⊆ C) :
      (C ∩ A).card + 2 = A.card := by
    have hj := card_sdiff_add_card_inter A C
    rw [extA A hA ha,p2,inter_comm] at hj
    omega
  have notSix (A : Finset V) (hA : A ∈ F) (ha : ¬ A ⊆ C) : A.card ≠ 6 :=
    fun h => ha (hunq A hA h ▸ Subset.rfl)
  let I (r : ℕ) := F.filter (fun A => A.card = r ∧ A ⊆ C)
  let E (r : ℕ) := F.filter (fun A => A.card = r ∧ ¬ A ⊆ C)
  have eFacts (r : ℕ) (A : Finset V) (ha : A ∈ E r) : A ∈ F ∧ A.card = r ∧ ¬ A ⊆ C :=
    mem_filter.mp ha
  have iFacts (r : ℕ) (A : Finset V) (ha : A ∈ I r) : A ∈ F ∧ A.card = r ∧ A ⊆ C :=
    mem_filter.mp ha
  have extJoin (A B : Finset V) (hA : A ∈ F) (hB : B ∈ F) (ha : ¬ A ⊆ C) :
      (A ∪ B).card ≠ 6 ∧ (A ∪ B).card ≠ 7 := by
    have hf := hu A hA B hB
    have hne : ¬ A ∪ B ⊆ C := fun h => ha (subset_union_left.trans h)
    exact ⟨notSix _ hf hne,h7 _ hf⟩
  have e5 : (E 5).card ≤ 2 := fiveFamily_full_pairs (E 5) U hU
    (fun A hA => ⟨hsub A (eFacts 5 A hA).1,(eFacts 5 A hA).2.1⟩) (by
      intro A hA B hB hne
      obtain ⟨ha,ha5,haC⟩ := eFacts 5 A hA
      obtain ⟨hb,hb5,_⟩ := eFacts 5 B hB
      have hgt := card_union_gt_of_same_card A B (ha5.trans hb5.symm) hne
      obtain ⟨no6,no7⟩ := extJoin A B ha hb haC
      have hj := hsub _ (hu A ha B hb)
      have hle := card_le_card hj
      exact eq_of_subset_of_card_le hj (by omega))
  have e4pair (A B : Finset V) (hA : A ∈ E 4) (hB : B ∈ E 4) (hne : A ≠ B) :
      (A ∪ B).card = 5 := by
    obtain ⟨ha,ha4,haC⟩ := eFacts 4 A hA
    obtain ⟨hb,hb4,hbC⟩ := eFacts 4 B hB
    have hgt := card_union_gt_of_same_card A B (ha4.trans hb4.symm) hne
    have hi := card_le_card (subset_inter (extP A ha haC) (extP B hb hbC))
    rw [p2] at hi
    have hj := card_union_add_card_inter A B
    obtain ⟨no6,_⟩ := extJoin A B ha hb haC
    omega
  have e4 : (E 4).card ≤ 3 := by
    by_contra h
    obtain ⟨A,ha⟩ := card_pos.mp (show 0 < (E 4).card by omega)
    have hpos : 0 < ((E 4).erase A).card := by rw [card_erase_of_mem ha]; omega
    obtain ⟨B,hB⟩ := card_pos.mp hpos
    obtain ⟨hne,hb⟩ := mem_erase.mp hB
    let K := A ∪ B
    have k5 : K.card = 5 := e4pair A B ha hb hne.symm
    have kF : K ∈ F := hu A (eFacts 4 A ha).1 B (eFacts 4 B hb).1
    have ka : ¬ K ⊆ C := fun hh => (eFacts 4 A ha).2.2 (subset_union_left.trans hh)
    have kP := extP K kF ka
    have hall (X : Finset V) (hx : X ∈ E 4) : X ⊆ K := by
      by_cases he : A = X
      · exact he ▸ subset_union_left
      have hb5 := e4pair A X ha hx he
      have hj := card_union_add_card_inter A X
      have hh := card_le_card (inter_subset_inter (show A ⊆ K from subset_union_left) (Subset.rfl : X ⊆ X))
      have hKJ := card_union_add_card_inter K X
      have hg := eFacts 4 X hx
      have hA4 := (eFacts 4 A ha).2.1
      obtain ⟨no6,_⟩ := extJoin K X kF hg.1 ka
      have sub : K = K ∪ X := eq_of_subset_of_card_le subset_union_left (by omega)
      exact sub.symm ▸ subset_union_right
    have hh : (E 4).card ≤ ((K \ P).powersetCard 2).card := by
      apply card_le_card_of_injOn (fun X => X \ P)
      · intro X hx
        obtain ⟨hF,h4,hout⟩ := eFacts 4 X hx
        exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left P (hall X hx),by
          rw [card_sdiff_of_subset (extP X hF hout),h4,p2]⟩
      · intro X hx Y hy he
        obtain ⟨hXF,_,hxC⟩ := eFacts 4 X hx
        obtain ⟨hYF,_,hyC⟩ := eFacts 4 Y hy
        have ep := congrArg (fun Z => Z ∪ P) he
        change (X \ P) ∪ P = (Y \ P) ∪ P at ep
        rw [sdiff_union_of_subset (extP X hXF hxC),sdiff_union_of_subset (extP Y hYF hyC)] at ep
        exact ep
    rw [card_powersetCard,card_sdiff_of_subset kP,k5,p2] at hh
    norm_num [Nat.choose] at hh
    omega
  have e3e4 : (E 3).card ≤ (E 4).card + 1 := by
    by_cases hN : (E 3).Nonempty
    · obtain ⟨A,ha⟩ := hN
      obtain ⟨haF,ha3,haC⟩ := eFacts 3 A ha
      have subP := extP A haF haC
      have partners (X : Finset V) (hx : X ∈ (E 3).erase A) :
          A ∪ X ∈ E 4 ∧ X = P ∪ ((A ∪ X) \ A) := by
        obtain ⟨hne,hx⟩ := mem_erase.mp hx
        obtain ⟨hxF,hx3,hxC⟩ := eFacts 3 X hx
        have px := extP X hxF hxC
        have hl := card_union_gt_of_same_card A X (ha3.trans hx3.symm) hne.symm
        have hh := card_union_add_card_inter A X
        have hs := card_le_card (subset_inter subP px)
        rw [p2] at hs
        have h4 : (A ∪ X).card = 4 := by omega
        have hPC : P = A ∩ X := eq_of_subset_of_card_le (subset_inter subP px) (by omega)
        refine ⟨mem_filter.mpr ⟨hu A haF X hxF,h4,fun h => haC (subset_union_left.trans h)⟩,?_⟩
        ext x
        rw [hPC]
        simp only [mem_union,mem_sdiff,mem_inter]
        tauto
      have hcard : ((E 3).erase A).card ≤ (E 4).card := by
        apply card_le_card_of_injOn (fun X => A ∪ X)
        · exact fun X hx => (partners X hx).1
        · intro X hx Y hy he
          change A ∪ X = A ∪ Y at he
          exact (partners X hx).2.trans (he.symm ▸ (partners Y hy).2.symm)
      rw [card_erase_of_mem ha] at hcard
      omega
    · rw [not_nonempty_iff_eq_empty.mp hN,card_empty]
      omega
  have forced (X : Finset V) (hx : X ∈ I 3) (A : Finset V) (hA : A ∈ F)
      (haC : ¬ A ⊆ C) (ha4 : A.card ≤ 4) : A ∩ C ⊆ X := by
    obtain ⟨hxF,hx3,hxC⟩ := iFacts 3 X hx
    have hXP : Disjoint X P := disjoint_left.mpr (fun x hx hp => (mem_sdiff.mp hp).2 (hxC hx))
    have hPX : (X ∪ P).card = 5 := by rw [card_union_of_disjoint hXP,hx3,p2]
    have hsub' : X ∪ P ⊆ A ∪ X :=
      union_subset subset_union_right ((extP A hA haC).trans subset_union_left)
    have hlo := card_le_card hsub'
    have hup := card_union_add_card_inter A X
    obtain ⟨no6,no7⟩ := extJoin A X hA hxF haC
    have eq : X ∪ P = A ∪ X := eq_of_subset_of_card_le hsub' (by omega)
    intro x hx
    obtain ⟨hxA,hC⟩ := mem_inter.mp hx
    have hmem : x ∈ X ∪ P := eq.symm ▸ mem_union_left X hxA
    exact (mem_union.mp hmem).resolve_right (fun hp => (mem_sdiff.mp hp).2 hC)
  have i3cap (K : Finset V) (hK : K ⊆ C) (hf : ∀ X ∈ I 3, K ⊆ X) :
      (I 3).card ≤ (6-K.card).choose (3-K.card) := by
    calc
      (I 3).card ≤ ((C \ K).powersetCard (3-K.card)).card := by
        apply card_le_card_of_injOn (fun X => X \ K)
        · intro X hx
          obtain ⟨_,hc3,hxc⟩ := iFacts 3 X hx
          exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left _ hxc,by
            rw [card_sdiff_of_subset (hf X hx),hc3]⟩
        · intro X hx Y hy he
          have ep := congrArg (fun Z => Z ∪ K) he
          change (X \ K) ∪ K = (Y \ K) ∪ K at ep
          rw [sdiff_union_of_subset (hf X hx),sdiff_union_of_subset (hf Y hy)] at ep
          exact ep
      _ = _ := by rw [card_powersetCard,card_sdiff_of_subset hK,hc]
  have i20 : (I 3).card ≤ 20 := by
    have h := i3cap ∅ (empty_subset C) (fun _ _ => empty_subset _)
    exact h.trans (by norm_num [Nat.choose])
  have i10 (e : 0 < (E 3).card) : (I 3).card ≤ 10 := by
    obtain ⟨A,ha⟩ := card_pos.mp e
    obtain ⟨hf,h3,hn⟩ := eFacts 3 A ha
    have h := i3cap (A ∩ C) inter_subset_right (fun X hx => forced X hx A hf hn (by omega))
    have j := extInter A hf hn
    rw [inter_comm] at j
    have h1 : (A ∩ C).card = 1 := by omega
    rw [h1] at h
    exact h.trans (by decide)
  have i4 (e : 0 < (E 4).card) : (I 3).card ≤ 4 := by
    obtain ⟨A,ha⟩ := card_pos.mp e
    obtain ⟨hf,h4,hn⟩ := eFacts 4 A ha
    have h := i3cap (A ∩ C) inter_subset_right (fun X hx => forced X hx A hf hn (by omega))
    have j := extInter A hf hn
    rw [inter_comm] at j
    have h2 : (A ∩ C).card = 2 := by omega
    rw [h2] at h
    exact h.trans (by decide)
  have i1 (e : 2 ≤ (E 4).card) : (I 3).card ≤ 1 := by
    obtain ⟨A,ha⟩ := card_pos.mp (show 0 < (E 4).card by omega)
    have hp : 0 < ((E 4).erase A).card := by rw [card_erase_of_mem ha]; omega
    obtain ⟨B,hB⟩ := card_pos.mp hp
    obtain ⟨hne,hb⟩ := mem_erase.mp hB
    obtain ⟨haF,ha4,haC⟩ := eFacts 4 A ha
    obtain ⟨hbF,hb4,hbC⟩ := eFacts 4 B hb
    have huF := hu A haF B hbF
    have huC : ¬ A ∪ B ⊆ C := fun hc' => haC (subset_union_left.trans hc')
    have hu5 := e4pair A B ha hb hne.symm
    have hj := extInter _ huF huC
    rw [inter_comm] at hj
    have h3 : ((A ∪ B) ∩ C).card = 3 := by omega
    have h := i3cap ((A ∪ B) ∩ C) inter_subset_right (by
      intro X hx x hmem
      obtain ⟨hX,hCx⟩ := mem_inter.mp hmem
      rcases mem_union.mp hX with hA|hB
      · exact forced X hx A haF haC (by omega) (mem_inter.mpr ⟨hA,hCx⟩)
      · exact forced X hx B hbF hbC (by omega) (mem_inter.mpr ⟨hB,hCx⟩))
    rw [h3] at h
    exact h.trans (by decide)
  let Z := F.filter (fun A => A.card = 0)
  have hz : Z.card ≤ 1 := card_le_one.mpr (fun A hA B hB =>
    (card_eq_zero.mp (mem_filter.mp hA).2).trans (card_eq_zero.mp (mem_filter.mp hB).2).symm)
  have singletonFilter (B : Finset V) (hb : B ∈ F) : F.filter (fun A => A = B) = {B} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact hb
  have hUC : U ≠ C := fun h => by rw [h,hc] at hU; omega
  have rank (A : Finset V) (ha : A ∈ F) :
      A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨ A.card = 6 ∨ A.card = 8 := by
    have hle := card_le_card (hsub A ha)
    have he := h7 A ha
    by_cases hne : A.Nonempty
    · have := hshort A ha hne
      omega
    · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne))
  have cCheck (hcount : 3*(I 3).card + 17*(E 3).card + 12*(E 4).card + 3*(E 5).card ≤ 78) :
      ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
        ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
    let lo (A : Finset V) : ℤ :=
      (if A = U then 48 else 0) + (if A = C then 36 else 0) +
      (if A.card = 0 then -6 else 0) + (if A.card = 3 ∧ A ⊆ C then -3 else 0) +
      (if A.card = 3 ∧ ¬ A ⊆ C then -17 else 0) +
      (if A.card = 4 ∧ ¬ A ⊆ C then -12 else 0) +
      (if A.card = 5 ∧ ¬ A ⊆ C then -3 else 0)
    have each (A : Finset V) (hA : A ∈ F) : lo A ≤ ∑ k ∈ C, contribution k A := by
      by_cases he : A = U
      · subst A
        have hno : ¬ U ⊆ C := fun hf => by have := card_le_card hf; omega
        rw [score_on_subset,inter_eq_left.mpr hcU]
        norm_num [lo,hU,hc,hUC,hno,-Finset.card_eq_zero]
      by_cases heC : A = C
      · subst A
        rw [score_on_subset,inter_self]
        norm_num [lo,hU,hc,hUC.symm,-Finset.card_eq_zero]
      have hr := rank A hA
      have no6 : A.card ≠ 6 := fun h => heC (hunq A hA h)
      have no8 : A.card ≠ 8 := fun h => he (eq_of_subset_of_card_le (hsub A hA) (by omega))
      by_cases ht : A ⊆ C
      · rw [sum_contribution C A ht,hc]
        rcases (show A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 by omega) with e|e|e|e <;>
          norm_num [lo,e,ht,he,heC,-Finset.card_eq_zero]
      · have hj := extInter A hA ht
        rw [score_on_subset,hc]
        rcases (show A.card = 3 ∨ A.card = 4 ∨ A.card = 5 by omega) with e|e|e
        · have h1 : (C ∩ A).card = 1 := by omega
          norm_num [lo,e,ht,he,heC,h1,-Finset.card_eq_zero]
        · have h2 : (C ∩ A).card = 2 := by omega
          norm_num [lo,e,ht,he,heC,h2,-Finset.card_eq_zero]
        · have h3 : (C ∩ A).card = 3 := by omega
          norm_num [lo,e,ht,he,heC,h3,-Finset.card_eq_zero]
    have hs : 0 ≤ ∑ A ∈ F, lo A := by
      simp only [lo,sum_add_distrib,← sum_filter,singletonFilter U htop,singletonFilter C hcF,sum_const,nsmul_eq_mul]
      change 0 ≤ (1 : ℤ)*48 + (1 : ℤ)*36 + (Z.card : ℤ)*(-6) +
        ((I 3).card : ℤ)*(-3) + ((E 3).card : ℤ)*(-17) +
        ((E 4).card : ℤ)*(-12) + ((E 5).card : ℤ)*(-3)
      omega
    have htotal : 0 ≤ ∑ k ∈ C, score F k := by
      simp only [score,sum_comm (s := C) (t := F)]
      exact hs.trans (sum_le_sum each)
    by_contra hn
    exact (not_lt_of_ge htotal) (sum_neg
      (fun k _ => lt_of_not_ge (fun hk => hn ⟨k,(score_nonneg_iff F k).1 hk⟩))
      (card_pos.mp (by omega)))
  by_cases ee3 : (E 3).card ≤ 1
  · apply cCheck
    by_cases ee4 : 0 < (E 4).card
    · have hi := i4 ee4
      omega
    · by_cases he : 0 < (E 3).card
      · have hi := i10 he
        omega
      · omega
  by_cases ee4 : (E 4).card ≤ 1
  · apply cCheck
    have hi := i4 (by omega)
    omega
  have hi := i1 (by omega : 2 ≤ (E 4).card)
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < (E 3).card by omega)
  have hp : 0 < ((E 3).erase A).card := by rw [card_erase_of_mem ha]; omega
  obtain ⟨B,hB⟩ := card_pos.mp hp
  obtain ⟨hne,hb⟩ := mem_erase.mp hB
  obtain ⟨haF,ha3,haC⟩ := eFacts 3 A ha
  obtain ⟨hbF,hb3,hbC⟩ := eFacts 3 B hb
  have noI4 (X : Finset V) (hx : X ∈ I 4) : False := by
    obtain ⟨hxF,hx4,hxC⟩ := iFacts 4 X hx
    have hXP : Disjoint X P := disjoint_left.mpr (fun x hx hp => (mem_sdiff.mp hp).2 (hxC hx))
    have hcard : (X ∪ P).card = 6 := by rw [card_union_of_disjoint hXP,hx4,p2]
    have hs : X ∪ P ⊆ A ∪ X :=
      union_subset subset_union_right ((extP A haF haC).trans subset_union_left)
    have hmin := card_le_card hs
    have hmax := card_union_add_card_inter A X
    obtain ⟨no6,no7⟩ := extJoin A X haF hxF haC
    omega
  have noI5 (X : Finset V) (hx : X ∈ I 5) : False := by
    obtain ⟨hxF,hx5,hxC⟩ := iFacts 5 X hx
    have hXP : Disjoint X P := disjoint_left.mpr (fun x hx hp => (mem_sdiff.mp hp).2 (hxC hx))
    have hcard : (X ∪ P).card = 7 := by rw [card_union_of_disjoint hXP,hx5,p2]
    have eq (Y : Finset V) (hyF : Y ∈ F) (hy3 : Y.card = 3) (hyC : ¬ Y ⊆ C) : Y = U \ X := by
      have hY := card_le_card (show X ∪ P ⊆ Y ∪ X from
        union_subset subset_union_right ((extP Y hyF hyC).trans subset_union_left))
      have hYmax := card_union_add_card_inter Y X
      have hn := (extJoin Y X hyF hxF hyC).2
      have hI : Y ∩ X = ∅ := card_eq_zero.mp (by omega)
      refine eq_of_subset_of_card_le ?_ (by rw [card_sdiff_of_subset (hsub X hxF),hU,hx5,hy3])
      intro x hxY
      refine mem_sdiff.mpr ⟨hsub Y hyF hxY,fun hm => ?_⟩
      have h : x ∈ Y ∩ X := mem_inter.mpr ⟨hxY,hm⟩
      simp [hI] at h
    exact hne ((eq B hbF hb3 hbC).trans (eq A haF ha3 haC).symm)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < P.card by omega)
  have hkC := (mem_sdiff.mp hk).2
  have hkU := (mem_sdiff.mp hk).1
  let lo (A : Finset V) : ℤ :=
    (if A = U then 8 else 0) + (if A = C then -7 else 0) +
    (if A.card = 0 then -1 else 0) + (if A.card = 3 ∧ A ⊆ C then -4 else 0) +
    (if A.card = 4 ∧ ¬ A ⊆ C then 4 else 0)
  have each (X : Finset V) (hx : X ∈ F) : lo X ≤ contribution k X := by
    by_cases eqU : X = U
    · subst X
      have hno : ¬ U ⊆ C := fun hf => by have := card_le_card hf; omega
      norm_num [lo,contribution,hU,hUC,hkU,hno,-Finset.card_eq_zero]
    by_cases eqC : X = C
    · subst X
      simp [lo,contribution,hc,hUC.symm,hkC,-Finset.card_eq_zero]
    have hr := rank X hx
    have no6 : X.card ≠ 6 := fun h => eqC (hunq X hx h)
    have no8 : X.card ≠ 8 := fun h => eqU (eq_of_subset_of_card_le (hsub X hx) (by omega))
    by_cases hxC : X ⊆ C
    · have hnk : k ∉ X := fun h => hkC (hxC h)
      have h4 : X.card ≠ 4 := fun h => noI4 X (mem_filter.mpr ⟨hx,h,hxC⟩)
      have h5 : X.card ≠ 5 := fun h => noI5 X (mem_filter.mpr ⟨hx,h,hxC⟩)
      rcases (show X.card = 0 ∨ X.card = 3 by omega) with h|h <;>
        norm_num [lo,contribution,h,eqU,eqC,hxC,hnk,-Finset.card_eq_zero]
    · have hkX := extP X hx hxC hk
      have hj := extInter X hx hxC
      rcases (show X.card = 3 ∨ X.card = 4 ∨ X.card = 5 by omega) with h|h|h <;>
        norm_num [lo,contribution,h,eqU,eqC,hxC,hkX,-Finset.card_eq_zero]
  have hs : 0 ≤ ∑ A ∈ F, lo A := by
    simp only [lo,sum_add_distrib,← sum_filter,singletonFilter U htop,singletonFilter C hcF,sum_const,nsmul_eq_mul]
    change 0 ≤ (1 : ℤ)*8 + (1 : ℤ)*(-7) + (Z.card : ℤ)*(-1) +
      ((I 3).card : ℤ)*(-4) + ((E 4).card : ℤ)*4
    omega
  exact ⟨k,(score_nonneg_iff F k).1 (hs.trans (sum_le_sum each))⟩

/-- With no seven-set, at most one six-set suffices independently of the
number of triples. This combines the large-free structure with the paired
outside-point argument. -/
theorem cardinalityWeighted_eight_at_most_one_six_no_seven
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hS : (F.filter (fun A => A.card = 6)).card ≤ 1)
    (h7 : ∀ A ∈ F, A.card ≠ 7) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let S := F.filter (fun A => A.card = 6)
  by_cases hex : S.Nonempty
  · obtain ⟨C,hC⟩ := hex
    obtain ⟨hcF,hc⟩ := mem_filter.mp hC
    exact cardinalityWeighted_eight_unique_six_no_seven F U C htop hU hcF hc hsub hu hshort
      (fun A ha h6 => card_le_one.mp hS _ (mem_filter.mpr ⟨ha,h6⟩) _ hC) h7
  · by_cases ht : (F.filter (fun A => A.card = 3)).card ≤ 6
    · exact cardinalityWeighted_eight_at_most_six_triples F U htop hU hsub hu hshort ht
    · apply cardinalityWeighted_eight_six_triples_no_large F U htop hU hsub hu hshort (by omega)
      intro A ha
      exact ⟨fun h6 => hex ⟨A,mem_filter.mpr ⟨ha,h6⟩⟩,h7 A ha⟩

#print axioms cardinalityWeighted_eight_unique_six_no_seven
#print axioms cardinalityWeighted_eight_at_most_one_six_no_seven
end UnionClosedBoundary
