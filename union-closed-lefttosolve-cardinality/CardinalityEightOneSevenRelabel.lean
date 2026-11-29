import CardinalityEightOneSevenCaps
import CardinalityEightOutsideSixTwins

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Arbitrary eight-point sets obey the rank caps after marking the
seven-set's outside point and the two missing coordinates of the outside six-set. -/
theorem eight_unique_seven_rank_caps
    (F : Finset (Finset V)) (U C D : Finset V) (x : V)
    (hU : U.card = 8) (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hCF : C ∈ F) (hc : C.card = 7)
    (hDF : D ∈ F) (hd : D.card = 6)
    (hxD : x ∈ D) (hxC : x ∉ C)
    (h7 : ∀ A ∈ F, A.card = 7 → A = C)
    (hl : 2 ≤ (F.filter (fun A => A.card = 6)).card) :
    let s := (F.filter (fun A => A.card = 6)).card
    let t := (F.filter (fun A => A.card = 3)).card
    let q := (F.filter (fun A => A.card = 4)).card
    (s = 2 ∧ t ≤ 14 ∧ q ≤ 11) ∨ (s = 3 ∧ t ≤ 11 ∧ q ≤ 8) ∨
    (s = 4 ∧ t ≤ 11 ∧ q ≤ 10) ∨ (s = 5 ∧ t ≤ 11 ∧ q ≤ 11) ∨
    (s = 6 ∧ t ≤ 15 ∧ q ≤ 15) := by
  classical
  let a : U := ⟨x,hsub D hDF hxD⟩
  have hCe : C = U.erase x := by
    apply eq_of_subset_of_card_le
    · intro y hy
      exact mem_erase.mpr ⟨fun h => hxC (h ▸ hy),hsub _ hCF hy⟩
    · rw [card_erase_of_mem a.property,hU,hc]
  have hK : (U \ D).card = 2 := by rw [card_sdiff_of_subset (hsub D hDF),hU,hd]
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < (U \ D).card)
  have hK1 : ((U \ D).erase y).card = 1 := by rw [card_erase_of_mem hy,hK]
  obtain ⟨z,hz⟩ := card_eq_one.mp hK1
  have hz' : z ∈ (U \ D).erase y := hz.symm ▸ mem_singleton_self _
  have hzy : z ≠ y := (mem_erase.mp hz').1
  have hzD := (mem_sdiff.mp (mem_erase.mp hz').2).2
  let b : U := ⟨y,(mem_sdiff.mp hy).1⟩
  let c : U := ⟨z,(mem_sdiff.mp (mem_erase.mp hz').2).1⟩
  have hba : b ≠ a := fun h => (mem_sdiff.mp hy).2 (by
    have he : y = x := congrArg Subtype.val h
    rwa [he])
  have hca : c ≠ a := fun h => hzD (by
    have he : z = x := congrArg Subtype.val h
    rwa [he])
  have hcb : c ≠ b := fun h => hzy (congrArg Subtype.val h)
  let e : U ≃ Fin 8 := U.equivFinOfCardEq hU
  let e₁ := e.trans (Equiv.swap (e a) (7 : Fin 8))
  have ha₁ : e₁ a = 7 := by simp [e₁]
  have hb₁ : e₁ b ≠ 7 := fun h => hba (e₁.injective (h.trans ha₁.symm))
  let e₂ := e₁.trans (Equiv.swap (e₁ b) (6 : Fin 8))
  have ha₂ : e₂ a = 7 := by
    change Equiv.swap (e₁ b) (6 : Fin 8) (e₁ a) = 7
    rw [ha₁,Equiv.swap_apply_of_ne_of_ne hb₁.symm (by decide)]
  have hb₂ : e₂ b = 6 := by simp [e₂]
  have hc₂a : e₂ c ≠ 7 := fun h => hca (e₂.injective (h.trans ha₂.symm))
  have hc₂b : e₂ c ≠ 6 := fun h => hcb (e₂.injective (h.trans hb₂.symm))
  let e₃ := e₂.trans (Equiv.swap (e₂ c) (5 : Fin 8))
  have ha₃ : e₃ a = 7 := by
    change Equiv.swap (e₂ c) (5 : Fin 8) (e₂ a) = 7
    rw [ha₂,Equiv.swap_apply_of_ne_of_ne hc₂a.symm (by decide)]
  have hb₃ : e₃ b = 6 := by
    change Equiv.swap (e₂ c) (5 : Fin 8) (e₂ b) = 6
    rw [hb₂,Equiv.swap_apply_of_ne_of_ne hc₂b.symm (by decide)]
  have hc₃ : e₃ c = 5 := by simp [e₃]
  let tr (C : Finset V) : Finset (Fin 8) := (C.subtype (fun x => x ∈ U)).map e₃.toEmbedding
  have memtr (x : U) (C : Finset V) : e₃ x ∈ tr C ↔ x.val ∈ C := by
    simp [tr]
  have trcard (C : Finset V) (hC : C ⊆ U) : (tr C).card = C.card := by
    rw [card_map,card_subtype,filter_eq_self.mpr hC]
  have trinj {C D : Finset V} (hC : C ⊆ U) (hD : D ⊆ U) (h : tr C = tr D) : C = D := by
    ext x
    constructor
    · intro hx
      exact (memtr ⟨x,hC hx⟩ D).mp (h ▸ (memtr ⟨x,hC hx⟩ C).mpr hx)
    · intro hx
      exact (memtr ⟨x,hD hx⟩ C).mp (h.symm ▸ (memtr ⟨x,hD hx⟩ D).mpr hx)
  have trunion (C D : Finset V) : tr (C ∪ D) = tr C ∪ tr D := by
    ext i
    obtain ⟨x,rfl⟩ := e₃.surjective i
    simp only [memtr,mem_union]
  have trerase (x : U) : tr (U.erase x.val) = univ.erase (e₃ x) := by
    ext i
    obtain ⟨y,rfl⟩ := e₃.surjective i
    simp only [memtr,mem_erase,mem_univ,and_true]
    exact ⟨fun h he => h.1 (congrArg Subtype.val (e₃.injective he)),
      fun h => ⟨fun he => h (congrArg e₃ (Subtype.ext he)),y.property⟩⟩
  let F' := F.image tr
  have hU' (C : Finset (Fin 8)) (hC : C ∈ F') (D : Finset (Fin 8)) (hD : D ∈ F') : C ∪ D ∈ F' := by
    obtain ⟨C₀,hC₀,rfl⟩ := mem_image.mp hC
    obtain ⟨D₀,hD₀,rfl⟩ := mem_image.mp hD
    rw [← trunion]
    exact mem_image.mpr ⟨_,hu _ hC₀ _ hD₀,rfl⟩
  have mark7 : EightOneSeven.bitset 127 = (univ : Finset (Fin 8)).erase 7 := by decide +kernel
  have markD : ∀ i : Fin 8, i ∈ EightOneSeven.bitset 159 ↔ i ≠ 6 ∧ i ≠ 5 := by decide +kernel
  have hDnorm : tr D = EightOneSeven.bitset 159 := by
    ext i
    obtain ⟨w,rfl⟩ := e₃.surjective i
    rw [memtr,markD,← hb₃,← hc₃]
    constructor
    · intro hw
      refine ⟨fun he => (mem_sdiff.mp hy).2 ?_,fun he => hzD ?_⟩
      · have ee : w.val = y := congrArg Subtype.val (e₃.injective he)
        rwa [ee] at hw
      · have ee : w.val = z := congrArg Subtype.val (e₃.injective he)
        rwa [ee] at hw
    · intro hw
      by_contra hdw
      have he : w.val ∈ U \ D := mem_sdiff.mpr ⟨w.property,hdw⟩
      by_cases hwy : w.val = y
      · exact hw.1 (congrArg e₃ (Subtype.ext hwy))
      · have hh : w.val ∈ (U \ D).erase y := mem_erase.mpr ⟨hwy,he⟩
        rw [hz,mem_singleton] at hh
        exact hw.2 (congrArg e₃ (Subtype.ext hh))
  have h7' (W : Finset (Fin 8)) (hW : W ∈ F') (hW7 : W.card = 7) :
      W = EightOneSeven.bitset 127 := by
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hW
    rw [trcard _ (hsub _ hX)] at hW7
    rw [h7 X hX hW7,hCe,show x = a.val from rfl,trerase,ha₃,mark7]
  have counts (r : ℕ) :
      (F'.filter (fun A => A.card = r)).card = (F.filter (fun A => A.card = r)).card := by
    have eqf : F'.filter (fun A => A.card = r) = (F.filter (fun A => A.card = r)).image tr := by
      ext X
      simp only [F',mem_filter,mem_image]
      constructor
      · rintro ⟨⟨W,hW,rfl⟩,hWr⟩
        exact ⟨W,⟨hW,(trcard _ (hsub _ hW)).symm.trans hWr⟩,rfl⟩
      · rintro ⟨W,⟨hW,hWr⟩,rfl⟩
        exact ⟨⟨W,hW,rfl⟩,(trcard _ (hsub _ hW)).trans hWr⟩
    rw [eqf,card_image_of_injOn (fun X hX Y hY eq =>
      trinj (hsub _ (mem_filter.mp hX).1) (hsub _ (mem_filter.mp hY).1) eq)]
  have hd' : EightOneSeven.bitset 159 ∈ F' := mem_image.mpr ⟨D,hDF,hDnorm⟩
  have res := EightOneSeven.canonical_unique_seven_caps F' hd' hU' h7' (by rwa [counts])
  simpa only [counts] using res

#print axioms eight_unique_seven_rank_caps
end UnionClosedBoundary
