import CardinalityEightOneSevenScoreBridge
import CardinalityEightOutsideSixTwins

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Transport the exact score audit back to the original ground set. -/
theorem eight_unique_seven_two_sixes_high_triple_score
    (F : Finset (Finset V)) (U C D E : Finset V) (x : V)
    (hU : U.card = 8) (htop : U ∈ F) (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hCF : C ∈ F) (hc : C.card = 7)
    (hDF : D ∈ F) (hd : D.card = 6)
    (hEF : E ∈ F) (he : E.card = 6) (heD : E ≠ D)
    (hxD : x ∈ D) (hxC : x ∉ C)
    (h7 : ∀ A ∈ F, A.card = 7 → A = C)
    (h6 : ∀ A ∈ F, A.card = 6 → A = D ∨ A = E)
    (hlo : 13 ≤ (F.filter (fun A => A.card = 3)).card)
    (hhi : (F.filter (fun A => A.card = 3)).card ≤ 14) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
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
  have h6' (W : Finset (Fin 8)) (hW : W ∈ F') (hW6 : W.card = 6) :
      W = EightOneSeven.bitset 159 ∨ W = tr E := by
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hW
    rw [trcard _ (hsub _ hX)] at hW6
    rcases h6 X hX hW6 with rfl|rfl
    · exact Or.inl hDnorm
    · exact Or.inr rfl
  have hmin' (W : Finset (Fin 8)) (hW : W ∈ F') (hn : W.Nonempty) : 3 ≤ W.card := by
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hW
    rw [trcard _ (hsub _ hX)]
    obtain ⟨j,hj⟩ := hn
    obtain ⟨y,rfl⟩ := e₃.surjective j
    exact hmin X hX ⟨y.val,(memtr y X).mp hj⟩
  have top' : (univ : Finset (Fin 8)) ∈ F' := by
    apply mem_image.mpr
    refine ⟨U,htop,?_⟩
    ext i
    obtain ⟨y,rfl⟩ := e₃.surjective i
    simp [memtr,y.property]
  have hc' : EightOneSeven.bitset 127 ∈ F' := by
    refine mem_image.mpr ⟨C,hCF,?_⟩
    rw [hCe,show x = a.val from rfl,trerase,ha₃,mark7]
  obtain ⟨i,hi⟩ := EightOneSeven.canonical_two_sixes_positive_score F' (tr E)
    top' hc' hd' (mem_image.mpr ⟨E,hEF,rfl⟩) ((trcard _ (hsub _ hEF)).trans he)
    (fun eq => heD (trinj (hsub _ hEF) (hsub _ hDF) (eq.trans hDnorm.symm)))
    hU' hmin' h6' h7' (by rwa [counts]) (by rwa [counts])
  obtain ⟨y,rfl⟩ := e₃.surjective i
  refine ⟨y.val,(score_nonneg_iff F y.val).1 ?_⟩
  rw [score,show F' = F.image tr from rfl,sum_image] at hi
  · have heq : (∑ A ∈ F, contribution (e₃ y) (tr A)) = score F y.val := by
      unfold score
      apply sum_congr rfl
      intro A hA
      simp [contribution,memtr,trcard _ (hsub _ hA)]
    rwa [heq] at hi
  · exact fun A hA B hB eq => trinj (hsub _ hA) (hsub _ hB) eq

#print axioms eight_unique_seven_two_sixes_high_triple_score
end UnionClosedBoundary
