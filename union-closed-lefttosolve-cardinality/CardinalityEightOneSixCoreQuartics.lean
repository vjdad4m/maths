import CardinalityEightDenseSixTriples
import CardinalitySixAvoidTwoMasks
import CardinalityInsideSixNoFives

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- If the only sextic contains every quartic, the two seven-sets supply
enough credit even with arbitrarily many triples. For at least fourteen
triples, any two quintics using both outside points would constrain the
inside triples to at most six. -/
theorem cardinalityWeighted_eight_one_six_all_quartics_inside
    (F : Finset (Finset V)) (U D : Finset V)
    (htop : U ∈ F) (hU : U.card = 8) (hdF : D ∈ F) (hd : D.card = 6)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (ht : 14 ≤ (F.filter (fun A => A.card = 3)).card)
    (hsingle : ∀ A ∈ F, A.card = 6 → A = D)
    (he : 2 ≤ (F.filter (fun A => A.card = 7)).card)
    (hqin : ∀ A ∈ F, A.card = 4 → A ⊆ D) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let w (A : Finset V) : ℤ := ∑ x ∈ D, contribution x A
  let I := F.filter (fun A => A.card = 5 ∧ A ⊆ D)
  let B := F.filter (fun A => A.card = 5 ∧ (A ∩ D).card = 3)
  let T := F.filter (fun A => A.card = 3)
  let N := F.filter (fun A => A.card = 3 ∧ ¬ A ⊆ D)
  let M := F.filter (fun A => A.card = 3 ∧ (A ∩ D).card = 1)
  let G := F.filter (fun A => A ⊆ D ∧ A.card = 3)
  let Q := F.filter (fun A => A.card = 4)
  let E := F.filter (fun A => A.card = 7)
  let Z := F.filter (fun A => A.card = 0)
  have hDU := hsub D hdF
  obtain ⟨_,hN,hM⟩ := eight_dense_six_triple_caps_full F U D hU hd hDU hsub hu hqin
  have hpart : G.card + N.card = T.card := by
    have hg : G ⊆ T := fun A ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.2⟩
    have hn : T \ G = N := by
      ext A
      simp only [G,N,T,mem_sdiff,mem_filter]
      tauto
    have h := card_sdiff_of_subset hg
    rw [hn] at h
    have hle := card_le_card hg
    omega
  change 14 ≤ T.card at ht
  change N.card ≤ 7 at hN
  have hG : 7 ≤ G.card := by omega
  have hG20 : G.card ≤ 20 := by
    have h := card_le_card (show G ⊆ D.powersetCard 3 from fun A ha =>
      mem_powersetCard.mpr (mem_filter.mp ha).2)
    rwa [card_powersetCard,hd] at h
  have hcredit : -41 ≤ -3*(G.card : ℤ)+6*(Q.card : ℤ)+19*(I.card : ℤ) := by
    by_cases hI : 1 ≤ I.card
    · have hzi : (1 : ℤ) ≤ I.card := by exact_mod_cast hI
      have hgz : (G.card : ℤ) ≤ 20 := by exact_mod_cast hG20
      omega
    · have hno (A : Finset V) (ha : A ∈ F) (had : A ⊆ D) : A.card ≠ 5 := by
        intro h5
        have h := card_pos.mpr (show I.Nonempty from ⟨A,mem_filter.mpr ⟨ha,h5,had⟩⟩)
        omega
      have hl := six_inside_no_five_triple_credit F D hd hu hno
      have qq : F.filter (fun A => A ⊆ D ∧ A.card = 4) = Q := by
        ext A
        simp only [Q,mem_filter]
        exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hqin A h.1 h.2,h.2⟩⟩
      rw [qq] at hl
      change 3*G.card ≤ 6+6*Q.card at hl
      omega
  have hB : B.card ≤ 1 := by
    by_contra! hb
    obtain ⟨X,hx,Y,hy,hxy⟩ := one_lt_card.mp hb
    let C := X ∩ D
    let D' := Y ∩ D
    have raw (A : Finset V) (ha : A ∈ B) : A ∈ F ∧ A.card = 5 ∧ (A ∩ D).card = 3 ∧
        A = (A ∩ D) ∪ (U \ D) := by
      obtain ⟨h1,h2,h3⟩ := mem_filter.mp ha
      have hh : A \ D = U \ D := eq_of_subset_of_card_le
        (sdiff_subset_sdiff_left D (hsub A h1)) (by
          have hc := card_sdiff_add_card_inter A D
          rw [card_sdiff_of_subset hDU,hU,hd]
          omega)
      exact ⟨h1,h2,h3,by rw [← hh,union_comm,sdiff_union_inter]⟩
    obtain ⟨hxF,hx5,hx3,hxEq⟩ := raw X hx
    obtain ⟨hyF,hy5,hy3,hyEq⟩ := raw Y hy
    have hCD : C ≠ D' := fun h => hxy (hxEq.trans ((congrArg (fun v => v ∪ (U \ D)) h).trans hyEq.symm))
    have join (A Z : Finset V) (ha : A ⊆ D) (haF : A ∈ F) (ha3 : A.card = 3)
        (hzF : Z ∈ F) (hz5 : Z.card = 5) (hzI : (Z ∩ D).card = 3) :
        (A ∩ (Z ∩ D)).card ≠ 2 := by
      intro h
      have hI : A ∩ (Z ∩ D) = A ∩ Z := by
        ext v
        simp only [mem_inter]
        exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,ha h.1⟩⟩
      rw [hI] at h
      have hc := card_union_add_card_inter A Z
      have eq := hsingle _ (hu _ haF _ hzF) (by omega)
      have hzd : Z ⊆ D := eq ▸ subset_union_right
      rw [inter_eq_left.mpr hzd] at hzI
      omega
    have tiny := six_avoid_two_intersections G D C D' hd
      ⟨inter_subset_right,hx3⟩ ⟨inter_subset_right,hy3⟩ hCD (fun A ha => by
        obtain ⟨haF,hAD,hA3⟩ := mem_filter.mp ha
        exact ⟨hAD,hA3,join A X hAD haF hA3 hxF hx5 hx3,
          join A Y hAD haF hA3 hyF hy5 hy3⟩)
    omega
  have hZ : Z.card ≤ 1 := by
    apply card_le_one.mpr
    intro A ha B hb
    rw [card_eq_zero.mp (mem_filter.mp ha).2,card_eq_zero.mp (mem_filter.mp hb).2]
  have each (A : Finset V) (hA : A ∈ F) :
      (if A = U then 48 else 0) + (if A = D then 36 else 0) +
      (if A.card = 0 then -6 else 0) + (if A.card = 3 then -3 else 0) +
      (if A.card = 3 ∧ ¬ A ⊆ D then -7 else 0) +
      (if A.card = 3 ∧ (A ∩ D).card = 1 then -7 else 0) +
      (if A.card = 4 then 6 else 0) +
      (if A.card = 5 ∧ A ⊆ D then 19 else 0) +
      (if A.card = 5 ∧ (A ∩ D).card = 3 then -3 else 0) +
      (if A.card = 7 then 27 else 0) ≤ w A := by
    have hmax := card_le_card (hsub A hA)
    have hmaxU := card_le_card (union_subset (hsub A hA) hDU)
    have hh := card_union_add_card_inter A D
    have hlow : A.card = 0 ∨ 3 ≤ A.card := by
      by_cases h : A.Nonempty
      · exact Or.inr (hmin A hA h)
      · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h))
    have hIiff : A ⊆ D ↔ (A ∩ D).card = A.card := by
      constructor
      · intro h
        rw [inter_eq_left.mpr h]
      · intro h
        have eql : A ∩ D = A := eq_of_subset_of_card_le inter_subset_left (by omega)
        exact eql ▸ inter_subset_right
    have hac : (A ∩ D).card ≤ A.card := card_le_card inter_subset_left
    have hdc : (A ∩ D).card ≤ D.card := card_le_card inter_subset_right
    dsimp only [w]
    rw [restricted_contribution,hd]
    rw [hU] at hmax hmaxU
    by_cases hAU : A = U
    · subst A
      have hUD : U ≠ D := fun he => by rw [he,hd] at hU; omega
      rw [inter_eq_right.mpr hDU]
      simp [hUD,hd,hU]
    rw [if_neg hAU]
    by_cases hAD : A = D
    · subst A
      simp [hd]
    rw [if_neg hAD]
    have n8 : A.card ≠ 8 := fun h => hAU (eq_of_subset_of_card_le (hsub _ hA) (by omega))
    rcases (show A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨
      A.card = 6 ∨ A.card = 7 by omega) with j|j|j|j|j|j
    · simp [j]
    · by_cases hAD : A ⊆ D
      · have hi := (hIiff.mp hAD).trans j
        simp [j,hAD,hi]
      · by_cases hh : (A ∩ D).card = 1
        · simp [j,hAD,hh]
        · simp [j,hAD,hh]; omega
    · have hh' : A ∩ D = A := inter_eq_left.mpr (hqin A hA j)
      simp [hh',j]
    · have hI3 : 3 ≤ (A ∩ D).card := by omega
      by_cases hs : A ⊆ D
      · have e : (A ∩ D).card = 5 := (hIiff.mp hs).trans j
        simp [j,hs,e]
      · by_cases he : (A ∩ D).card = 3
        · simp [j,hs,he]
        · simp [j,hs,he]; omega
    · simp [j]; omega
    · simp [j]; omega

  have fU : F.filter (fun A => A = U) = {U} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact htop
  have fD : F.filter (fun A => A = D) = {D} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact hdF
  have sumlow := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_add_distrib,sum_add_distrib,sum_add_distrib] at sumlow
  simp only [← sum_filter,fU,fD,sum_const,nsmul_eq_mul,card_singleton,Int.ofNat_one,one_mul] at sumlow
  change (48 : ℤ)+36+(Z.card : ℤ)*(-6)+(T.card : ℤ)*(-3)+(N.card : ℤ)*(-7)+(M.card : ℤ)*(-7)+(Q.card : ℤ)*6+
    (I.card : ℤ)*19+(B.card : ℤ)*(-3)+(E.card : ℤ)*27 ≤ ∑ A ∈ F, w A at sumlow
  have zpart : (G.card : ℤ) + N.card = T.card := by exact_mod_cast hpart
  have ze : (2 : ℤ) ≤ E.card := by exact_mod_cast he
  have zn : (N.card : ℤ) ≤ 7 := by exact_mod_cast hN
  have zm : (M.card : ℤ) ≤ 1 := by exact_mod_cast hM
  have zb : (B.card : ℤ) ≤ 1 := by exact_mod_cast hB
  have zz : (Z.card : ℤ) ≤ 1 := by exact_mod_cast hZ
  have pos : (0 : ℤ) ≤ ∑ A ∈ F, w A := by omega
  have both : (∑ x ∈ D, score F x) = ∑ A ∈ F, w A := by simp only [w,score,sum_comm (s := D)]
  by_contra! hn
  have hm : ∀ x ∈ D, score F x ≤ -1 := by
    intro x _
    exact Int.lt_add_one_iff.mp (by
      have bad := hn x
      have hbad : ¬ 0 ≤ score F x := fun hx => (not_le_of_gt bad) ((score_nonneg_iff F x).mp hx)
      omega)
  have all := sum_le_sum hm
  rw [both,sum_const,nsmul_eq_mul,hd] at all
  omega

#print axioms cardinalityWeighted_eight_one_six_all_quartics_inside
end UnionClosedBoundary
