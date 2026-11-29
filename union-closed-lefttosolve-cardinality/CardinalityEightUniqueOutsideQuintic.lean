import CardinalityFourPairScore

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- In the unique outside quintic slice, any outside triple lets us
choose a point whose incidence balance on the outside triples is at
least -5 and whose remaining losses are confined to four specific sets. -/
theorem cardinalityWeighted_eight_unique_outside_quintic_with_triple
    (F : Finset (Finset V)) (U C D : Finset V) (x : V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hcF : C ∈ F) (hc : C.card = 7)
    (hdF : D ∈ F) (hd : D.card = 5)
    (hxU : x ∈ U) (hxC : x ∉ C) (hxD : x ∈ D)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hout : ∀ A ∈ F, x ∈ A → A ≠ U → A.card ≤ 5)
    (huniq : ∀ A ∈ F, x ∈ A → A.card = 5 → A = D)
    (htriple : ∃ A ∈ F, x ∈ A ∧ A.card = 3) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let W := D.erase x
  let E := insert x (U \ D)
  let T := F.filter (fun A => x ∈ A ∧ A.card = 3)
  have hT (A : Finset V) : A ∈ T ↔ A ∈ F ∧ x ∈ A ∧ A.card = 3 := by
    simp only [T,mem_filter]
  have hDsub := hsub D hdF
  have hW : W.card = 4 := by rw [card_erase_of_mem hxD,hd]
  have hE : E.card = 4 := by
    rw [card_insert_of_notMem (by simp [hxD]),card_sdiff_of_subset hDsub,hU,hd]
  have hC : C = U.erase x := by
    apply eq_of_subset_of_card_le
    · intro y hy
      exact mem_erase.mpr ⟨fun e => hxC (e ▸ hy),hsub C hcF hy⟩
    · rw [card_erase_of_mem hxU,hU,hc]
  have outside (A : Finset V) (hA : A ∈ F) (hx : x ∈ A) (hAU : A ≠ U) :
      A ⊆ D ∨ A = E := by
    have hA5 := hout A hA hx hAU
    by_cases hAD : A ∪ D = U
    · have cInter := card_union_add_card_inter A D
      rw [hAD,hU,hd] at cInter
      have hxI : 0 < (A ∩ D).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,hxD⟩⟩
      have hn5 : A.card ≠ 5 := by
        intro ee
        have hEq := huniq A hA hx ee
        subst A
        rw [union_self] at hAD
        exact hAU hAD
      have hA4 : A.card = 4 := by omega
      have hEA : E ⊆ A := by
        intro y hy
        rcases mem_insert.mp hy with he | he
        · exact he.symm ▸ hx
        · have hyu : y ∈ A ∪ D := hAD.symm ▸ (mem_sdiff.mp he).1
          exact (mem_union.mp hyu).resolve_right (mem_sdiff.mp he).2
      exact Or.inr (eq_of_subset_of_card_le hEA (by rw [hA4,hE])).symm
    · have h5 := hout (A ∪ D) (hu A hA D hdF) (mem_union_left _ hx) hAD
      have heq : D = A ∪ D := eq_of_subset_of_card_le subset_union_right (by omega)
      exact Or.inl (heq ▸ subset_union_left)
  have triples_sub (A : Finset V) (ha : A ∈ T) : A ⊆ D := by
    obtain ⟨hAf,hAx,hA3⟩ := (hT A).1 ha
    rcases outside A hAf hAx (by intro e; rw [e,hU] at hA3; omega) with h | h
    · exact h
    · rw [h,hE] at hA3
      omega
  let P := T.image (fun A => A.erase x)
  have hTP : P ⊆ W.powersetCard 2 := by
    intro A hA
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    obtain ⟨_,hx,h3⟩ := (hT B).1 hB
    exact mem_powersetCard.mpr ⟨fun y hy => mem_erase.mpr ⟨(mem_erase.mp hy).1,
      triples_sub B hB (mem_erase.mp hy).2⟩,by rw [card_erase_of_mem hx,h3]⟩
  have hPc : P.card = T.card := by
    apply card_image_of_injOn
    intro A ha B hb he
    have h1 := insert_erase ((hT A).mp ha).2.1
    have h2 := insert_erase ((hT B).mp hb).2.1
    exact h1.symm.trans ((congrArg (insert x) he).trans h2)
  obtain ⟨Q,hQ,hQx,hQ3⟩ := htriple
  obtain ⟨v,hvW,⟨p,hp,hvp⟩,hInc⟩ := pair_score_four W hW P hTP
    ⟨Q.erase x,mem_image.mpr ⟨Q,(hT Q).mpr ⟨hQ,hQx,hQ3⟩,rfl⟩⟩
  obtain ⟨R,hR,rfl⟩ := mem_image.mp hp
  obtain ⟨hRF,hRx,hR3⟩ := (hT R).mp hR
  have hvx := (mem_erase.mp hvW).1
  have hvD := (mem_erase.mp hvW).2
  have hvR : v ∉ R := fun h => hvp (mem_erase.mpr ⟨hvx,h⟩)
  have hvU := hDsub hvD
  have hvC : v ∈ C := hC.symm ▸ mem_erase.mpr ⟨hvx,hvU⟩
  have inc_image : (T.filter (fun A => v ∈ A)).image (fun A => A.erase x) =
      P.filter (fun A => v ∈ A) := by
    ext A
    constructor
    · intro h
      obtain ⟨B,hB,rfl⟩ := mem_image.mp h
      obtain ⟨hb,hv⟩ := mem_filter.mp hB
      exact mem_filter.mpr ⟨mem_image.mpr ⟨B,hb,rfl⟩,mem_erase.mpr ⟨hvx,hv⟩⟩
    · intro h
      obtain ⟨ha,hv⟩ := mem_filter.mp h
      obtain ⟨B,hB,rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨B,mem_filter.mpr ⟨hB,(mem_erase.mp hv).2⟩,rfl⟩
  have inc_eq : (P.filter (fun A => v ∈ A)).card = (T.filter (fun A => v ∈ A)).card := by
    rw [← inc_image]
    apply card_image_of_injOn
    intro A ha B hb he
    have h1 := insert_erase ((hT A).mp (mem_filter.mp ha).1).2.1
    have h2 := insert_erase ((hT B).mp (mem_filter.mp hb).1).2.1
    exact h1.symm.trans ((congrArg (insert x) he).trans h2)
  rw [hPc,inc_eq] at hInc
  let L := W.erase v
  let M := D.erase v
  have hL : L.card = 3 := by rw [card_erase_of_mem hvW,hW]
  have hM : M.card = 4 := by rw [card_erase_of_mem hvD,hd]
  have mids : ∀ A ∈ F, A ∉ T → v ∉ A → A ∈ ({∅,L,M,E} : Finset (Finset V)) := by
    intro A ha haT hva
    have hAU : A ≠ U := fun e => hva (e.symm ▸ hvU)
    by_cases hx : x ∈ A
    · rcases outside A ha hx hAU with hAD | he
      · have hA5 := hout A ha hx hAU
        have hAmin := hmin A ha ⟨x,hx⟩
        have hA3 : A.card ≠ 3 := fun h => haT ((hT A).mpr ⟨ha,hx,h⟩)
        have hAM : A ⊆ M := fun y hy => mem_erase.mpr ⟨fun e => hva (e ▸ hy),hAD hy⟩
        have hEq := eq_of_subset_of_card_le hAM (by omega : M.card ≤ A.card)
        simp [hEq]
      · simp [he]
    · by_cases hA0 : A = ∅
      · simp [hA0]
      · have hAR : A ∪ R ≠ U := fun e => (mem_union.mp (e.symm ▸ hvU)).elim hva hvR
        have hARF := hu A ha R hRF
        have hRAD : A ∪ R ⊆ D := by
          rcases outside (A ∪ R) hARF (mem_union_right _ hRx) hAR with h | h
          · exact h
          · have hRe : R ⊆ E := h ▸ subset_union_right
            have Rone : R ⊆ ({x} : Finset V) := by
              intro y hy
              rcases mem_insert.mp (hRe hy) with h' | h'
              · exact mem_singleton.mpr h'
              · exact False.elim ((mem_sdiff.mp h').2 (triples_sub R hR hy))
            have early := card_le_card Rone
            simp only [card_singleton] at early
            omega
        have hAL : A ⊆ L := by
          intro y hy
          exact mem_erase.mpr ⟨fun e => hva (e ▸ hy),
            mem_erase.mpr ⟨fun e => hx (e ▸ hy),hRAD (mem_union_left _ hy)⟩⟩
        have hAl := hmin A ha (nonempty_iff_ne_empty.mpr hA0)
        have he := eq_of_subset_of_card_le hAL (by omega : L.card ≤ A.card)
        simp [he]
  let Pos := T.filter (fun A => v ∈ A)
  let Neg := T.filter (fun A => v ∉ A)
  let G := F \ T
  have hsplit : Pos.card + Neg.card = T.card := card_filter_add_card_filter_not (fun A => v ∈ A)
  have hTscore : -5 ≤ score T v := by
    unfold score
    rw [← sum_filter_add_sum_filter_not T (fun A => v ∈ A)]
    change -5 ≤ ∑ A ∈ Pos, contribution v A + ∑ A ∈ Neg, contribution v A
    have hp : ∑ A ∈ Pos, contribution v A = (Pos.card : ℤ) * 3 := by
      calc
        _ = ∑ _ ∈ Pos, (3 : ℤ) := sum_congr rfl (fun A hA => by
          obtain ⟨ha,hh⟩ := mem_filter.mp hA
          simp [contribution,hh,((hT A).mp ha).2.2])
        _ = _ := by simp
    have hn : ∑ A ∈ Neg, contribution v A = (Neg.card : ℤ) * (-4) := by
      calc
        _ = ∑ _ ∈ Neg, (-4 : ℤ) := sum_congr rfl (fun A hA => by
          obtain ⟨ha,hh⟩ := mem_filter.mp hA
          simp [contribution,hh,((hT A).mp ha).2.2])
        _ = _ := by simp
    rw [hp,hn]
    have hni : (Pos.card : ℤ) + Neg.card = T.card := by exact_mod_cast hsplit
    have hIi : 4 * (T.card : ℤ) ≤ 7 * Pos.card + 5 := by exact_mod_cast hInc
    omega
  have hGscore : 5 ≤ score G v := by
    unfold score
    rw [← sum_filter_add_sum_filter_not G (fun A => v ∈ A)]
    let Apos := G.filter (fun A => v ∈ A)
    let Aneg := G.filter (fun A => v ∉ A)
    let K : Finset (Finset V) := {U,C,D}
    let J : Finset (Finset V) := {∅,L,M,E}
    change 5 ≤ (∑ A ∈ Apos, contribution v A) + ∑ A ∈ Aneg, contribution v A
    have hK : K ⊆ Apos := by
      intro A h
      simp only [K,mem_insert,mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · simp [Apos,G,htop,hvU,hT,hU]
      · simp [Apos,G,hcF,hvC,hT,hxC]
      · simp [Apos,G,hdF,hvD,hT,hd]
    have hJ : Aneg ⊆ J := by
      intro A h
      obtain ⟨hg,hv⟩ := mem_filter.mp h
      exact mids A (mem_sdiff.mp hg).1 (mem_sdiff.mp hg).2 hv
    have hUC : U ≠ C := fun h => by rw [h,hc] at hU; omega
    have hUD : U ≠ D := fun h => by rw [h,hd] at hU; omega
    have hCD : C ≠ D := fun h => by rw [h,hd] at hc; omega
    have hEM : M ≠ E := fun he => by
      have hvE : v ∉ E := by simp [E,hvx,hvD]
      have hsub' : U \ D ⊆ D := by
        intro y hy
        have heY : y ∈ E := mem_insert_of_mem hy
        exact (mem_erase.mp (he.symm ▸ heY)).2
      have hzero : U \ D = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun y hy => (mem_sdiff.mp hy).2 (hsub' hy))
      have h3 := card_sdiff_of_subset hDsub
      rw [hzero,card_empty,hU,hd] at h3
      omega
    have hNo (A B : Finset V) (hh : A.card ≠ B.card) : A ≠ B := fun h => hh (congrArg card h)
    have hpos : (20 : ℤ) ≤ ∑ A ∈ Apos, contribution v A := by
      calc
        _ = ∑ A ∈ K, contribution v A := by
          simp [K,hUC,hUD,hCD,contribution,hvU,hvC,hvD,hU,hc,hd]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hK (fun A ha _ => by
          simp [contribution,(mem_filter.mp ha).2])
    have hneg : (-(15 : ℤ)) ≤ ∑ A ∈ Aneg, contribution v A := by
      have bound : ∑ A ∈ Aneg, ((A.card : ℤ) + 1) ≤ 15 := by
        calc
          _ ≤ ∑ A ∈ J, ((A.card : ℤ) + 1) :=
            sum_le_sum_of_subset_of_nonneg hJ (fun _ _ _ => by positivity)
          _ = _ := by
            have n1 : (∅ : Finset V) ≠ L := hNo _ _ (by simp [hL])
            have n2 : (∅ : Finset V) ≠ M := hNo _ _ (by simp [hM])
            have n3 : (∅ : Finset V) ≠ E := hNo _ _ (by simp [hE])
            have n4 : L ≠ M := hNo _ _ (by simp [hL,hM])
            have n5 : L ≠ E := hNo _ _ (by simp [hL,hE])
            simp [J,n1,n2,n3,n4,n5,hEM,hL,hM,hE]
      have sum_neg : ∑ A ∈ Aneg, contribution v A = -(∑ A ∈ Aneg, ((A.card : ℤ) + 1)) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro A hA
        simp [contribution,(mem_filter.mp hA).2]
        omega
      omega
    omega
  refine ⟨v,(score_nonneg_iff F v).mp ?_⟩
  have hTS : T ⊆ F := filter_subset _ _
  unfold score at *
  rw [← sum_sdiff hTS]
  change 0 ≤ (∑ A ∈ G, contribution v A) + ∑ A ∈ T, contribution v A
  omega

#print axioms cardinalityWeighted_eight_unique_outside_quintic_with_triple
end UnionClosedBoundary
