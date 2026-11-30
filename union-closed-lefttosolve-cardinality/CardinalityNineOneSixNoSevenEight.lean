import CardinalityLargeTopFewRanks

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- The order-nine case with no seven- or eight-sets and a unique sextic.
A lower set outside the sextic has to contain the entire complementary
triple. Such a set is incompatible with any triple inside the sextic. -/
theorem cardinalityWeighted_nine_one_six_no_seven_eight
    (F : Finset (Finset V)) (U D : Finset V)
    (htop : U ∈ F) (hU : U.card = 9) (hDF : D ∈ F) (hd : D.card = 6)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hsmall : ∀ A ∈ F, A ≠ U → A.card ≤ 6)
    (hS : ∀ A ∈ F, A.card = 6 → A = D) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let O := U \ D
  have hDU := hsub _ hDF
  have hO : O.card = 3 := by rw [card_sdiff_of_subset hDU,hU,hd]
  have hUD : U ≠ D := fun e => by rw [e,hd] at hU; omega
  let I := F.filter (fun A => A.card = 3 ∧ A ⊆ D)
  let T := F.filter (fun A => A.card = 3 ∧ ¬ A ⊆ D)
  let Q := F.filter (fun A => A.card = 4 ∧ ¬ A ⊆ D)
  let P := F.filter (fun A => A.card = 5 ∧ ¬ A ⊆ D)
  let Z := F.filter (fun A => A.card = 0)
  have out (A : Finset V) (hA : A ∈ F) (hAD : ¬ A ⊆ D) : O ⊆ A := by
    have eq : A ∪ D = U := by
      by_contra h
      have h6 := hsmall _ (hu _ hA _ hDF) h
      have ceq : D = A ∪ D := eq_of_subset_of_card_le subset_union_right (by omega)
      exact hAD (ceq ▸ subset_union_left)
    intro x hx
    exact (mem_union.mp (eq.symm ▸ (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2
  have cI : I.card ≤ 20 := by
    have h := card_le_card (show I ⊆ D.powersetCard 3 from fun A ha =>
      mem_powersetCard.mpr ⟨(mem_filter.mp ha).2.2,(mem_filter.mp ha).2.1⟩)
    rwa [card_powersetCard,hd] at h
  have cT : T.card ≤ 1 := by
    apply card_le_one.mpr
    intro A ha B hb
    have eq (A : Finset V) (hA : A ∈ T) : O = A := by
      obtain ⟨ha,h3,hs⟩ := mem_filter.mp hA
      exact eq_of_subset_of_card_le (out _ ha hs) (by omega)
    exact (eq A ha).symm.trans (eq B hb)
  have cP : P.card ≤ 1 := by
    apply card_le_one.mpr
    intro A ha B hb
    by_contra hne
    obtain ⟨haF,ha5,haD⟩ := mem_filter.mp ha
    obtain ⟨hbF,hb5,hbD⟩ := mem_filter.mp hb
    have ic := card_le_card (subset_inter (out A haF haD) (out B hbF hbD))
    have uc := card_union_add_card_inter A B
    have hUF := hu _ haF _ hbF
    have hn : A ∪ B ≠ U := fun e => by rw [e] at uc; omega
    have hU6 := hsmall _ hUF hn
    have hU5 : ¬ (A ∪ B).card ≤ 5 := fun hc =>
      hne ((eq_of_subset_of_card_le subset_union_left (by omega : (A ∪ B).card ≤ A.card)).trans
        (eq_of_subset_of_card_le subset_union_right (by omega : (A ∪ B).card ≤ B.card)).symm)
    have eq := hS _ hUF (by omega)
    exact haD (eq ▸ subset_union_left)
  have cQ : Q.card ≤ 2 := by
    by_contra! h
    obtain ⟨A,hA,B,hB,C,hC,hab,hac,hbc⟩ := two_lt_card.mp h
    have w (A : Finset V) (ha : A ∈ Q) : ∃ a, a ∉ O ∧ A = insert a O := by
      obtain ⟨haF,ha4,haD⟩ := mem_filter.mp ha
      have hc := out A haF haD
      have hf : (A \ O).card = 1 := by rw [card_sdiff_of_subset hc,ha4,hO]
      obtain ⟨a,ha⟩ := card_eq_one.mp hf
      have hot : a ∈ A \ O := ha.symm ▸ mem_singleton_self _
      have eq : A = insert a O := by
        have he := sdiff_union_of_subset hc
        rw [ha,singleton_union] at he
        exact he.symm
      exact ⟨a,(mem_sdiff.mp hot).2,eq⟩
    obtain ⟨a,ha,rfl⟩ := w A hA
    obtain ⟨b,hb,rfl⟩ := w B hB
    obtain ⟨c,hc,rfl⟩ := w C hC
    have eab : a ≠ b := fun e => hab (by rw [e])
    have eac : a ≠ c := fun e => hac (by rw [e])
    have ebc : b ≠ c := fun e => hbc (by rw [e])
    let L := (insert a O ∪ insert b O) ∪ insert c O
    have lEq : L = insert a (insert b (insert c O)) := by ext x; simp [L]; tauto
    have l6 : L.card = 6 := by
      rw [lEq,card_insert_of_notMem (by simp [eab,eac,ha]),
        card_insert_of_notMem (by simp [ebc,hb]),card_insert_of_notMem hc,hO]
    have hLF : L ∈ F := hu _ (hu _ (mem_filter.mp hA).1 _ (mem_filter.mp hB).1) _ (mem_filter.mp hC).1
    have e := hS _ hLF l6
    exact (mem_filter.mp hA).2.2 (e ▸ subset_union_left.trans subset_union_left)
  have cZ : Z.card ≤ 1 := card_le_one.mpr (fun A ha B hb =>
    (card_eq_zero.mp (mem_filter.mp ha).2).trans (card_eq_zero.mp (mem_filter.mp hb).2).symm)
  have noTogether (A B : Finset V) (ha : A ∈ I) (hb : B ∈ F)
      (hb5 : B.card ≤ 5) (hbD : ¬ B ⊆ D) : False := by
    obtain ⟨haF,ha3,haD⟩ := mem_filter.mp ha
    have hBO := out B hb hbD
    have dis : Disjoint A O := Finset.disjoint_left.mpr (fun x hx hxO => (mem_sdiff.mp hxO).2 (haD hx))
    have h6 := card_le_card (union_subset (subset_union_left : A ⊆ A ∪ B)
      (hBO.trans subset_union_right))
    rw [card_union_of_disjoint dis,ha3,hO] at h6
    have h8 := card_union_le A B
    have hU' : A ∪ B ≠ U := fun e => by rw [e] at h8; omega
    have hs := hsmall _ (hu _ haF _ hb) hU'
    have e := hS _ (hu _ haF _ hb) (by omega)
    exact hbD (e ▸ subset_union_right)
  let W (A : Finset V) : ℤ := ∑ k ∈ D, contribution k A
  have each (A : Finset V) (ha : A ∈ F) :
      (if A = U then 54 else 0) + (if A = D then 36 else 0) -
      (if A.card = 0 then 6 else 0) -
      (if A.card = 3 ∧ A ⊆ D then 3 else 0) -
      (if A.card = 3 ∧ ¬ A ⊆ D then 24 else 0) -
      (if A.card = 4 ∧ ¬ A ⊆ D then 21 else 0) -
      (if A.card = 5 ∧ ¬ A ⊆ D then 14 else 0) ≤ W A := by
    dsimp only [W]
    rw [restricted_contribution,hd]
    by_cases hAU : A = U
    · subst A
      rw [inter_eq_right.mpr hDU]
      simp [hU,hd,hUD]
    rw [if_neg hAU]
    by_cases hAD : A = D
    · subst A
      simp [hd]
    rw [if_neg hAD]
    have h6 := hsmall _ ha hAU
    have hno6 : A.card ≠ 6 := fun e => hAD (hS _ ha e)
    have hva : A.card = 0 ∨ 3 ≤ A.card := by
      by_cases hn : A.Nonempty
      · exact Or.inr (hmin _ ha hn)
      · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn))
    by_cases hc : A ⊆ D
    · rw [inter_eq_left.mpr hc]
      rcases (show A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 by omega) with j|j|j|j <;>
        simp [hc,j]
    · have hcO := out A ha hc
      have hs := card_le_card (sdiff_subset_sdiff_left D (hsub _ ha))
      change (A \ D).card ≤ O.card at hs
      have hb := card_sdiff_add_card_inter A D
      have h0 : A.card ≠ 0 := fun e => hc (by simp [card_eq_zero.mp e])
      rcases (show A.card = 3 ∨ A.card = 4 ∨ A.card = 5 by omega) with j|j|j <;>
        rw [j] <;> norm_num [hc] <;> omega
  have fU : F.filter (fun A => A = U) = {U} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact htop
  have fD : F.filter (fun A => A = D) = {D} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact hDF
  have hsum := sum_le_sum each
  simp only [sum_sub_distrib,sum_add_distrib,← sum_filter,fU,fD,sum_const,
    nsmul_eq_mul,card_singleton,Int.ofNat_one,one_mul] at hsum
  change (54 : ℤ)+36-(Z.card : ℤ)*6-(I.card : ℤ)*3-(T.card : ℤ)*24-
    (Q.card : ℤ)*21-(P.card : ℤ)*14 ≤ ∑ A ∈ F, W A at hsum
  have pos : (0 : ℤ) ≤ ∑ A ∈ F, W A := by
    have zi : (I.card : ℤ) ≤ 20 := by exact_mod_cast cI
    have zt : (T.card : ℤ) ≤ 1 := by exact_mod_cast cT
    have zq : (Q.card : ℤ) ≤ 2 := by exact_mod_cast cQ
    have zp : (P.card : ℤ) ≤ 1 := by exact_mod_cast cP
    have zz : (Z.card : ℤ) ≤ 1 := by exact_mod_cast cZ
    by_cases hi : I.Nonempty
    · obtain ⟨A,hA⟩ := hi
      have cap (r : ℕ) (hr : r ≤ 5) :
          F.filter (fun B => B.card = r ∧ ¬ B ⊆ D) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro B hb
        obtain ⟨hB,hBr,hBD⟩ := mem_filter.mp hb
        exact noTogether _ _ hA hB (by omega) hBD
      have t0 : T = ∅ := cap 3 (by decide)
      have q0 : Q = ∅ := cap 4 (by decide)
      have p0 : P = ∅ := cap 5 (by decide)
      rw [t0,q0,p0] at hsum
      norm_num at hsum
      omega
    have i0 : I = ∅ := not_nonempty_iff_eq_empty.mp hi
    rw [i0] at hsum
    norm_num at hsum
    omega
  have link : (∑ k ∈ D, score F k) = ∑ A ∈ F, W A := by simp only [W,score,sum_comm (s := D)]
  by_contra! hn
  have neg (k : V) (_ : k ∈ D) : score F k ≤ -1 := by
    have bad : ¬ 0 ≤ score F k := fun hh => (not_le_of_gt (hn k)) ((score_nonneg_iff F k).mp hh)
    omega
  have hh := sum_le_sum neg
  rw [link,sum_const,nsmul_eq_mul,hd] at hh
  omega

#print axioms cardinalityWeighted_nine_one_six_no_seven_eight
end UnionClosedBoundary
