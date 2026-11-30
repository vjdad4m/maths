import CardinalityEightDenseSixScore

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Eleven of the fifteen quartics on a sextic force at least five
of the sextic's six quintics. -/
theorem eleven_quartics_inside_force_five_quintics
    (F : Finset (Finset V)) (D : Finset V) (hd : D.card = 6)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hq : 11 ≤ (F.filter (fun A => A.card = 4)).card)
    (hqin : ∀ A ∈ F, A.card = 4 → A ⊆ D) :
    5 ≤ (F.filter (fun A => A.card = 5)).card := by
  classical
  let Q := F.filter (fun A => A.card = 4)
  let P := F.filter (fun A => A.card = 5)
  let B := D.powersetCard 4 \ Q
  let M := D.powersetCard 5 \ P
  change 11 ≤ Q.card at hq
  have hQD : Q ⊆ D.powersetCard 4 := fun A ha => mem_powersetCard.mpr
    ⟨hqin A (mem_filter.mp ha).1 (mem_filter.mp ha).2,(mem_filter.mp ha).2⟩
  have hB : B.card ≤ 4 := by
    dsimp only [B]
    rw [card_sdiff_of_subset hQD,card_powersetCard,hd]
    change 15 - Q.card ≤ 4
    omega
  have miss (A : Finset V) (hA : A ∈ M) : 4 ≤ (A.powersetCard 4 \ Q).card := by
    obtain ⟨hAD,hAn⟩ := mem_sdiff.mp hA
    have hA5 := (mem_powersetCard.mp hAD).2
    have hn : (A.powersetCard 4 ∩ Q).card ≤ 1 := by
      apply card_le_one.mpr
      intro X hX Y hY
      by_contra hne
      obtain ⟨hXA,hXQ⟩ := mem_inter.mp hX
      obtain ⟨hYA,hYQ⟩ := mem_inter.mp hY
      obtain ⟨hx,hx4⟩ := mem_powersetCard.mp hXA
      obtain ⟨hy,hy4⟩ := mem_powersetCard.mp hYA
      have eq : X ∪ Y = A := eq_of_subset_of_card_le (union_subset hx hy) (by
        by_contra! he
        have eX : X = X ∪ Y := eq_of_subset_of_card_le subset_union_left (by omega)
        have eY : Y = X ∪ Y := eq_of_subset_of_card_le subset_union_right (by omega)
        exact hne (eX.trans eY.symm))
      exact hAn (mem_filter.mpr ⟨eq ▸ hu X (mem_filter.mp hXQ).1 Y (mem_filter.mp hYQ).1,hA5⟩)
    have ell : (A.powersetCard 4).card = 5 := by rw [card_powersetCard,hA5]; decide
    have ht := card_sdiff_add_card_inter (A.powersetCard 4) Q
    omega
  have hM : M.card ≤ 1 := by
    apply card_le_one.mpr
    intro X hX Y hY
    by_contra hne
    let J := X.powersetCard 4 \ Q
    let K := Y.powersetCard 4 \ Q
    have bx : 4 ≤ J.card := miss X hX
    have by' : 4 ≤ K.card := miss Y hY
    obtain ⟨hXD,_⟩ := mem_sdiff.mp hX
    obtain ⟨hYD,_⟩ := mem_sdiff.mp hY
    obtain ⟨hXD,hX5⟩ := mem_powersetCard.mp hXD
    obtain ⟨hYD,hY5⟩ := mem_powersetCard.mp hYD
    have hs (V₀ : Finset V) (h : V₀ ⊆ D) : V₀.powersetCard 4 \ Q ⊆ B := by
      intro A hA
      obtain ⟨hAV,hn⟩ := mem_sdiff.mp hA
      exact mem_sdiff.mpr ⟨mem_powersetCard.mpr
        ⟨(mem_powersetCard.mp hAV).1.trans h,(mem_powersetCard.mp hAV).2⟩,hn⟩
    have hi : (X ∩ Y).card ≤ 4 := by
      by_contra! h
      have eX : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (by omega)
      have eY : X ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact hne (eX.symm.trans eY)
    have short : (J ∩ K).card ≤ 1 := by
      apply card_le_one.mpr
      intro A hA C hC
      have val (V₀ : Finset V) (h : V₀ ∈ J ∩ K) : V₀ = X ∩ Y := by
        obtain ⟨h1,h2⟩ := mem_inter.mp h
        obtain ⟨h1c,h4⟩ := mem_powersetCard.mp (mem_sdiff.mp h1).1
        obtain ⟨h2c,_⟩ := mem_powersetCard.mp (mem_sdiff.mp h2).1
        exact eq_of_subset_of_card_le (subset_inter h1c h2c) (by omega)
      exact (val A hA).trans (val C hC).symm
    have h1 := card_union_add_card_inter J K
    have h2 := card_le_card (union_subset (hs _ hXD) (hs _ hYD))
    change (J ∪ K).card ≤ B.card at h2
    omega
  have h6 : (D.powersetCard 5).card = 6 := by rw [card_powersetCard,hd]; decide
  have h := card_sdiff_add_card_inter (D.powersetCard 5) P
  change M.card + ((D.powersetCard 5) ∩ P).card = _ at h
  have k := card_le_card (inter_subset_right : (D.powersetCard 5) ∩ P ⊆ P)
  change 5 ≤ P.card
  omega

#print axioms eleven_quartics_inside_force_five_quintics
end UnionClosedBoundary
