import CardinalityEightCliqueBounds

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Relabel the two omitted coordinates before applying the small-board bound. -/
theorem eight_two_seven_quartic_bound
    (F : Finset (Finset V)) (U S : Finset V)
    (hU : U.card = 8) (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (he : (F.filter (fun A => A.card = 7)).card = 2)
    (h6 : ∀ A ∈ F, A.card = 6 → A = S)
    (hs : S = ∅ ∨ S ∈ F ∧ S.card = 6) :
    (F.filter (fun A => A.card = 4)).card ≤ (if S = ∅ then 7 else 15) := by
  classical
  let E := F.filter (fun A => A.card = 7)
  change E.card = 2 at he
  obtain ⟨A,hA⟩ := card_pos.mp (by omega : 0 < E.card)
  have hrem : (E.erase A).card = 1 := by rw [card_erase_of_mem hA,he]
  obtain ⟨B,hB⟩ := card_eq_one.mp hrem
  have hmB : B ∈ E.erase A := by rw [hB]; exact mem_singleton_self _
  obtain ⟨hne,hBE⟩ := mem_erase.mp hmB
  obtain ⟨hAF,hA7⟩ := mem_filter.mp hA
  obtain ⟨hBF,hB7⟩ := mem_filter.mp hBE
  have only7 (C : Finset V) (hc : C ∈ F) (hc7 : C.card = 7) : C = A ∨ C = B := by
    by_cases e : C = A
    · exact Or.inl e
    right
    have hm : C ∈ E.erase A := mem_erase.mpr ⟨e,mem_filter.mpr ⟨hc,hc7⟩⟩
    rwa [hB,mem_singleton] at hm
  have missing {C : Finset V} (hcU : C ⊆ U) (hc7 : C.card = 7) :
      ∃ x ∈ U, C = U.erase x := by
    have h : (U \ C).card = 1 := by rw [card_sdiff_of_subset hcU,hU,hc7]
    obtain ⟨x,hx⟩ := card_eq_one.mp h
    have hm : x ∈ U \ C := hx.symm ▸ mem_singleton_self _
    refine ⟨x,(mem_sdiff.mp hm).1,?_⟩
    apply eq_of_subset_of_card_le
    · intro y hy
      exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hm).2 (e ▸ hy),hcU hy⟩
    · rw [card_erase_of_mem (mem_sdiff.mp hm).1,hU,hc7]
  obtain ⟨a,ha,hAe⟩ := missing (hsub A hAF) hA7
  obtain ⟨b,hb,hBe⟩ := missing (hsub B hBF) hB7
  let a' : U := ⟨a,ha⟩
  let b' : U := ⟨b,hb⟩
  have hab : b' ≠ a' := fun h => hne (by
    have hv : b = a := congrArg Subtype.val h
    rw [hAe,hBe,hv])
  let e : U ≃ Fin 8 := U.equivFinOfCardEq hU
  let e₁ := e.trans (Equiv.swap (e a') (7 : Fin 8))
  have ha₁ : e₁ a' = 7 := by simp [e₁]
  have hb₁ : e₁ b' ≠ 7 := fun h => hab (e₁.injective (h.trans ha₁.symm))
  let e₂ := e₁.trans (Equiv.swap (e₁ b') (6 : Fin 8))
  have ha₂ : e₂ a' = 7 := by
    change Equiv.swap (e₁ b') (6 : Fin 8) (e₁ a') = 7
    rw [ha₁,Equiv.swap_apply_of_ne_of_ne hb₁.symm (by decide)]
  have hb₂ : e₂ b' = 6 := by simp [e₂]
  let tr (C : Finset V) : Finset (Fin 8) := (C.subtype (fun x => x ∈ U)).map e₂.toEmbedding
  have memtr (x : U) (C : Finset V) : e₂ x ∈ tr C ↔ x.val ∈ C := by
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
    obtain ⟨x,rfl⟩ := e₂.surjective i
    simp only [memtr,mem_union]
  have trerase (x : U) : tr (U.erase x.val) = univ.erase (e₂ x) := by
    ext i
    obtain ⟨y,rfl⟩ := e₂.surjective i
    simp only [memtr,mem_erase,mem_univ,and_true]
    exact ⟨fun h he => h.1 (congrArg Subtype.val (e₂.injective he)),
      fun h => ⟨fun he => h (congrArg e₂ (Subtype.ext he)),y.property⟩⟩
  let F' := F.image tr
  have hU' (C : Finset (Fin 8)) (hC : C ∈ F') (D : Finset (Fin 8)) (hD : D ∈ F') : C ∪ D ∈ F' := by
    obtain ⟨C₀,hC₀,rfl⟩ := mem_image.mp hC
    obtain ⟨D₀,hD₀,rfl⟩ := mem_image.mp hD
    rw [← trunion]
    exact mem_image.mpr ⟨_,hu _ hC₀ _ hD₀,rfl⟩
  have h7' (C : Finset (Fin 8)) (hC : C ∈ F') (hC7 : C.card = 7) :
      C = univ.erase 7 ∨ C = univ.erase 6 := by
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hC
    rw [trcard _ (hsub _ hX)] at hC7
    rcases only7 X hX hC7 with rfl|rfl
    · left
      rw [hAe,show a = a'.val from rfl,trerase,ha₂]
    · right
      rw [hBe,show b = b'.val from rfl,trerase,hb₂]
  have h6' (C : Finset (Fin 8)) (hC : C ∈ F') (hC6 : C.card = 6) : C = tr S := by
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hC
    rw [trcard _ (hsub _ hX)] at hC6
    rw [h6 X hX hC6]
  have hzero : tr ∅ = ∅ := by
    ext i
    obtain ⟨x,rfl⟩ := e₂.surjective i
    simp [memtr]
  have hs' : tr S = ∅ ∨ tr S ∈ F' ∧ (tr S).card = 6 := by
    rcases hs with rfl|⟨hSf,hS6⟩
    · exact Or.inl hzero
    · exact Or.inr ⟨mem_image.mpr ⟨_,hSf,rfl⟩,(trcard _ (hsub _ hSf)).trans hS6⟩
  have hSsub : S ⊆ U := by
    rcases hs with rfl|⟨hSf,_⟩
    · exact empty_subset _
    · exact hsub S hSf
  have hn : tr S = ∅ ↔ S = ∅ := ⟨fun h => trinj hSsub (empty_subset _) (h.trans hzero.symm),
    fun h => h.symm ▸ hzero⟩
  have eqf : F'.filter (fun C => C.card = 4) = (F.filter (fun C => C.card = 4)).image tr := by
    ext X
    simp only [F',mem_filter,mem_image]
    constructor
    · rintro ⟨⟨C,hC,rfl⟩,h4⟩
      exact ⟨C,⟨hC,(trcard _ (hsub _ hC)).symm.trans h4⟩,rfl⟩
    · rintro ⟨C,⟨hC,h4⟩,rfl⟩
      exact ⟨⟨C,hC,rfl⟩,(trcard _ (hsub _ hC)).trans h4⟩
  have h := eight_marked_quartic_bound F' (tr S) hU' h7' h6' hs'
  rw [eqf,card_image_of_injOn (fun X hX Y hY eq =>
    trinj (hsub _ (mem_filter.mp hX).1) (hsub _ (mem_filter.mp hY).1) eq)] at h
  simpa only [hn] using h

#print axioms eight_two_seven_quartic_bound
end UnionClosedBoundary
