import CardinalityEightOutsideSixTwins
import CardinalityTwinShadowThreeFives
import CardinalityInsideSixOneFive
import CardinalityEightTwinScoreFourFives
import CardinalityTriplesPairsQuartics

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

/-- With one seven-set, two six-sets, one through the outside point,
and at most four quintics, averaging scores on the six-set succeeds. -/
theorem cardinalityWeighted_eight_two_sixes_unique_seven_four_fives
    (F : Finset (Finset V)) (U C D B : Finset V) (x : V)
    (htop : U ∈ F) (hU : U.card = 8) (hcF : C ∈ F) (hc : C.card = 7)
    (hdF : D ∈ F) (hd : D.card = 6) (hxC : x ∉ C) (hxD : x ∈ D)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hbF : B ∈ F) (hb : B.card = 6) (hbD : B ≠ D)
    (h7 : ∀ A ∈ F, A.card = 7 → A = C) (h6 : ∀ A ∈ F, A.card = 6 → A = D ∨ A = B)
    (hfives : (F.filter (fun A => A.card = 5)).card ≤ 4) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let K := U \ D
  obtain ⟨hK,htwin,_⟩ := eight_outside_six_twins F U C D x hU hcF hc hdF hd hxC hxD hsub hu h7
  change K.card = 2 at hK
  have Kdis : Disjoint D K := disjoint_left.mpr (fun y hy hyK => (mem_sdiff.mp hyK).2 hy)
  have Kn : K.Nonempty := card_pos.mp (by omega : 0 < K.card)
  have hKout (A : Finset V) (ha : K ⊆ A) : ¬ A ⊆ D := by
    intro hs
    obtain ⟨v,hv⟩ := Kn
    exact disjoint_left.mp Kdis (hs (ha hv)) hv
  have hKiff (A : Finset V) (ha : A ∈ F) : ¬ A ⊆ D ↔ K ⊆ A := by
    exact ⟨fun h => (htwin A ha).resolve_left h,hKout A⟩
  have hSdiff (A : Finset V) (ha : A ∈ F) : A \ K = A ∩ D := by
    ext v
    simp only [mem_sdiff,mem_inter,K]
    exact ⟨fun h => ⟨h.1,by by_contra hn; exact h.2 ⟨hsub A ha h.1,hn⟩⟩,
      fun h => ⟨h.1,fun h' => h'.2 h.2⟩⟩
  let E (r : Nat) := F.filter (fun A => K ⊆ A ∧ A.card = r)
  let Q := (F.filter (fun A => K ⊆ A)).image (fun A => A \ K)
  have qsub : ∀ A ∈ Q, A ⊆ D := by
    intro A hA
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    rw [hSdiff B (mem_filter.mp hB).1]
    exact inter_subset_right
  have qu : ∀ A ∈ Q, ∀ B ∈ Q, A ∪ B ∈ Q := by
    intro A hA B hB
    obtain ⟨AA,hAA,rfl⟩ := mem_image.mp hA
    obtain ⟨BB,hBB,rfl⟩ := mem_image.mp hB
    obtain ⟨fa,ka⟩ := mem_filter.mp hAA
    obtain ⟨fb,_⟩ := mem_filter.mp hBB
    refine mem_image.mpr ⟨AA ∪ BB,mem_filter.mpr ⟨hu AA fa BB fb,ka.trans subset_union_left⟩,?_⟩
    ext v
    simp only [mem_sdiff,mem_union]
    tauto
  have shadowEq (j : Nat) :
      (E (j+2)).image (fun A => A \ K) = Q.filter (fun A => A.card = j) := by
    ext A
    constructor
    · intro h
      obtain ⟨B,hB,rfl⟩ := mem_image.mp h
      obtain ⟨bf,bK,br⟩ := mem_filter.mp hB
      exact mem_filter.mpr ⟨mem_image.mpr ⟨B,mem_filter.mpr ⟨bf,bK⟩,rfl⟩,
        by rw [card_sdiff_of_subset bK,br,hK]; omega⟩
    · intro h
      obtain ⟨hQ,hj⟩ := mem_filter.mp h
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hQ
      obtain ⟨bf,bK⟩ := mem_filter.mp hB
      have c := card_le_card bK
      rw [card_sdiff_of_subset bK,hK] at hj
      refine mem_image.mpr ⟨B,mem_filter.mpr ⟨bf,bK,?_⟩,rfl⟩
      omega
  have shadowCard (j : Nat) : (Q.filter (fun A => A.card = j)).card = (E (j+2)).card := by
    rw [← shadowEq]
    apply card_image_of_injOn
    intro A ha B hb he
    have h := congrArg (fun Z => Z ∪ K) he
    change (A \ K) ∪ K = (B \ K) ∪ K at h
    rwa [sdiff_union_of_subset (mem_filter.mp ha).2.1,sdiff_union_of_subset (mem_filter.mp hb).2.1] at h
  let I5 := F.filter (fun A => A ⊆ D ∧ A.card = 5)
  have hInsideAndOutside : I5.card + (E 5).card ≤ 4 := by
    have hsub' : I5 ∪ E 5 ⊆ F.filter (fun A => A.card = 5) := by
      apply union_subset
      · exact fun A hA => mem_filter.mpr ⟨(mem_filter.mp hA).1,(mem_filter.mp hA).2.2⟩
      · exact fun A hA => mem_filter.mpr ⟨(mem_filter.mp hA).1,(mem_filter.mp hA).2.2⟩
    have hdis : Disjoint I5 (E 5) :=
      disjoint_left.mpr (fun A ha hb => hKout A (mem_filter.mp hb).2.1 (mem_filter.mp ha).2.1)
    have h := (card_le_card hsub').trans hfives
    rwa [card_union_of_disjoint hdis] at h
  by_cases hre : 4 ≤ (E 5).card
  · have hn : ∀ A ∈ F, A ⊆ D → A.card ≠ 5 := by
      intro A ha hAD h5
      have hA : A ∈ I5 := mem_filter.mpr ⟨ha,hAD,h5⟩
      have hp := card_pos.mpr ⟨A,hA⟩
      omega
    exact eight_twin_score_four_exterior_fives F U C D B x htop hU hcF hc hdF hd
      hxC hxD hbF hb hbD hsub hu hmin h7 hn hre
  have E5_le : (E 5).card ≤ 3 := by omega
  have E6_le : (E 6).card ≤ 1 := by
    apply card_le_one.mpr
    intro A hA A' hA'
    have claim (X : Finset V) (hX : X ∈ E 6) : X = B := by
      obtain ⟨hx,hkx,h6x⟩ := mem_filter.mp hX
      exact (h6 X hx h6x).resolve_left (fun e => hKout X hkx (e ▸ Subset.rfl))
    exact (claim A hA).trans (claim A' hA').symm
  have qT : (Q.filter (fun A => A.card = 3)).card ≤ 3 := by rw [shadowCard 3]; exact E5_le
  have qR : (Q.filter (fun A => A.card = 4)).card ≤ 1 := by rw [shadowCard 4]; exact E6_le
  have hE3 := twin_shadow_at_most_three_triples_singletons Q D qsub qu qT
  have hE4 := twin_shadow_three_triples_one_quartic_pairs Q qu qT qR
  rw [shadowCard 1] at hE3
  rw [shadowCard 2] at hE4
  have hE3' : (E 3).card ≤ 3 := hE3
  have hE4' : (E 4).card ≤ 4 := hE4
  let I (j : Nat) := F.filter (fun A => A ⊆ D ∧ A.card = j)
  have hInside : 3 * (I 3).card ≤ 15 + 6 * (I 4).card := by
    have hh := three_triples_le_pairs_plus_six_quartics (I 3) (I 4) D
      (fun A hA => (mem_filter.mp hA).2) (fun A hA => (mem_filter.mp hA).2) (by
        intro A hA B hB _ hint
        obtain ⟨ha,hAd,hA3⟩ := mem_filter.mp hA
        obtain ⟨hb,hBd,hB3⟩ := mem_filter.mp hB
        have hi := card_union_add_card_inter A B
        exact mem_filter.mpr ⟨hu A ha B hb,union_subset hAd hBd,by omega⟩)
    rw [hd] at hh
    exact hh
  have credit : 3 * (I 3).card + 17 * (E 3).card + 12 * (E 4).card + 3 * (E 5).card ≤
      115 + 6 * (I 4).card := by
    by_cases extreme : (E 3).card = 3 ∧ 4 ≤ (E 4).card
    · have ht3 := twin_shadow_three_singletons_four_pairs_triples Q D qsub qu
        (by rw [shadowCard 1]; exact extreme.1) (by rw [shadowCard 2]; exact extreme.2)
      rw [shadowCard 3] at ht3
      have ht3' : 3 ≤ (E 5).card := ht3
      have hsmall5 : I5.card ≤ 1 := by omega
      have hlocal : 3 * (I 3).card ≤ 6 + 6*(I 4).card :=
        six_inside_at_most_one_five_triple_credit F D hd hu hsmall5
      omega
    · push Not at extreme
      by_cases s3 : (E 3).card = 3
      · have hP := extreme s3
        omega
      · omega
  let charge (A : Finset V) : ℤ :=
    (if A = ∅ then 6 else 0) + (if A ⊆ D ∧ A.card = 3 then 3 else 0) +
    (if K ⊆ A ∧ A.card = 3 then 17 else 0) +
    (if K ⊆ A ∧ A.card = 4 then 12 else 0) +
    (if K ⊆ A ∧ A.card = 5 then 3 else 0) -
    (if A ⊆ D ∧ A.card = 4 then 6 else 0)
  let value (A : Finset V) : ℤ := ∑ k ∈ D, contribution k A
  have wint (A : Finset V) (hA : A ∈ F) (hNot : ¬ A ⊆ D) : (D ∩ A).card + 2 = A.card := by
    have hkA := (hKiff A hA).mp hNot
    have hca := card_sdiff_of_subset hkA
    rw [hSdiff A hA,hK,inter_comm A D] at hca
    have hka := card_le_card hkA
    omega
  have hgood : ∀ A ∈ F, 0 ≤ value A + charge A := by
    intro A ha
    dsimp only [value]
    rw [score_on_subset,hd]
    by_cases e0 : A = ∅
    · simp [e0,charge]
    have h3 := hmin A ha (nonempty_iff_ne_empty.mpr e0)
    by_cases hA : A ⊆ D
    · have hN : ¬ K ⊆ A := fun h => hKout A h hA
      have hi : D ∩ A = A := inter_eq_right.mpr hA
      rw [hi]
      by_cases hr : A.card = 3
      · simp [charge,e0,hA,hN,hr]
      · by_cases hr4 : A.card = 4
        · simp [charge,e0,hA,hN,hr4]
        have hA4 : (A.card : ℤ) ≥ 4 := by omega
        have hh : 0 ≤ ((A.card : ℤ)-4) * (2*(A.card : ℤ)+3) := mul_nonneg (by omega) (by omega)
        simp [charge,e0,hA,hN,hr,hr4]
        nlinarith
    · have hKsub := (hKiff A ha).1 hA
      have hi := wint A ha hA
      rcases (show A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨ 6 ≤ A.card by omega) with hr|hr|hr|hr
      · have hh : (D ∩ A).card = 1 := by omega
        simp [charge,e0,hA,hKsub,hr,hh]
      · have hh : (D ∩ A).card = 2 := by omega
        simp [charge,e0,hA,hKsub,hr,hh]
      · have hh : (D ∩ A).card = 3 := by omega
        simp [charge,e0,hA,hKsub,hr,hh]
      · have hx : (A.card : ℤ) ≥ 6 := by omega
        have he : ((D ∩ A).card : ℤ) = (A.card : ℤ) - 2 := by omega
        have hN3 : A.card ≠ 3 := by omega
        have hN4 : A.card ≠ 4 := by omega
        have hN5 : A.card ≠ 5 := by omega
        have hh : 0 ≤ ((A.card : ℤ)-6) * (2*(A.card : ℤ)+3) := mul_nonneg (by omega) (by omega)
        simp [charge,e0,hA,hN3,hN4,hN5,he]
        nlinarith
  let H : Finset (Finset V) := {U,C,D,B}
  have hHF : H ⊆ F := by simp [H,insert_subset_iff,htop,hcF,hdF,hbF]
  have hUC : U ≠ C := fun e => by rw [e,hc] at hU; omega
  have hUD : U ≠ D := fun e => by rw [e,hd] at hU; omega
  have hCD : C ≠ D := fun e => by rw [e,hd] at hc; omega
  have hUCout : ¬ U ⊆ D := fun h => hUD (eq_of_subset_of_card_le h (by omega))
  have hCCout : ¬ C ⊆ D := fun h => by have h' := card_le_card h; omega
  have hUB : U ≠ B := fun e => by rw [e,hb] at hU; omega
  have hCB : C ≠ B := fun e => by rw [e,hb] at hc; omega
  have hBOut : ¬ B ⊆ D := fun h => hbD (eq_of_subset_of_card_le h (by omega))
  have hvalB : value B + charge B = 10 := by
    have he : (D ∩ B).card = 4 := by have hh := wint B hbF hBOut; omega
    have hne : B ≠ ∅ := by intro e; simp [e] at hb
    simp [value,score_on_subset,charge,hd,hb,he,hne]
  have hvalU : value U + charge U = 48 := by
    have he : (D ∩ U).card = 6 := by rw [inter_eq_left.mpr (hsub D hdF),hd]
    have hne : U ≠ ∅ := by intro e; simp [e] at hU
    simp [value,score_on_subset,charge,hU,hd,he,hne]
  have hvalC : value C + charge C = 27 := by
    have he : (D ∩ C).card = 5 := by have hh := wint C hcF hCCout; omega
    have hne : C ≠ ∅ := by intro e; simp [e] at hc
    simp [value,score_on_subset,charge,hc,hd,he,hne]
  have hvalD : value D + charge D = 36 := by
    have hne : D ≠ ∅ := by intro e; simp [e] at hd
    simp [value,score_on_subset,charge,hd,hne]
  have paid : (121 : ℤ) ≤ ∑ A ∈ F, (value A + charge A) := by
    calc
      _ = ∑ A ∈ H, (value A + charge A) := by simp [H,hUC,hUD,hCD,hUB,hCB,hbD.symm,hvalU,hvalC,hvalD,hvalB]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hHF (fun A hA _ => hgood A hA)
  have taxTerm (p : Finset V → Prop) [DecidablePred p] (n : ℤ) :
      (∑ A ∈ F, (if p A then n else 0)) = (F.filter p).card * n := by
    rw [← sum_filter]
    simp only [sum_const,nsmul_eq_mul]
  have hEmpty : (F.filter (fun A => A = ∅)).card ≤ 1 := by
    apply card_le_one.mpr
    intro A ha B hb
    exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  have taxes : ∑ A ∈ F, charge A ≤ 121 := by
    simp only [charge,sum_sub_distrib,sum_add_distrib,taxTerm]
    change ((F.filter (fun A => A = ∅)).card : ℤ) * 6 +
      ((I 3).card : ℤ) * 3 +
      ((E 3).card : ℤ) * 17 + ((E 4).card : ℤ) * 12 + ((E 5).card : ℤ) * 3 -
      ((I 4).card : ℤ) * 6 ≤ 121
    have hp : 3 * ((I 3).card : ℤ) + 17 * (E 3).card + 12 * (E 4).card +
        3 * (E 5).card ≤ 115 + 6 * (I 4).card := by exact_mod_cast credit
    have e1 : ((F.filter (fun A => A = ∅)).card : ℤ) ≤ 1 := by exact_mod_cast hEmpty
    omega
  rw [sum_add_distrib] at paid
  have hsum : 0 ≤ ∑ k ∈ D, score F k := by
    unfold score
    rw [sum_comm]
    change 0 ≤ ∑ A ∈ F, value A
    omega
  by_contra hh
  have hneg : ∀ k ∈ D, score F k < 0 := fun k _ =>
    lt_of_not_ge (fun hk => hh ⟨k,(score_nonneg_iff F k).1 hk⟩)
  exact (not_lt_of_ge hsum) (sum_neg hneg ⟨x,hxD⟩)

#print axioms cardinalityWeighted_eight_two_sixes_unique_seven_four_fives
end UnionClosedBoundary
