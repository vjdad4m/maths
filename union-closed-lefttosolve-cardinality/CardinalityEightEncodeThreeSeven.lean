import CardinalityEightOneSevenBoard
import Mathlib.Logic.Equiv.Fintype

namespace UnionClosedBoundary
open Finset EightOneSeven

variable {V : Type*} [DecidableEq V]

private theorem invBits : ∀ a : Fin 256, bits (bitset a.val) = a.val := by decide +kernel
private theorem encUnion (X Y : Finset (Fin 8)) : bits (X ∪ Y) = bits X ||| bits Y := by
  have h := invBits ⟨_,Nat.or_lt_two_pow (n := 8) (bits_lt X) (bits_lt Y)⟩
  simpa only [bitset_union,bitset_bits] using h

/-- Encode the ground set into eight bits, marking the three missing coordinates. -/
theorem encode_three_seven_family
    (F : Finset (Finset V)) (U : Finset V)
    (hU : U.card = 8) (hsub : ∀ A ∈ F, A ⊆ U)
    (he : (F.filter (fun A => A.card = 7)).card = 3) :
    ∃ enc : Finset V → ℕ,
      (∀ A ∈ F, enc A < 256) ∧
      (∀ A ∈ F, width (enc A) = A.card) ∧
      (∀ A B, enc (A ∪ B) = enc A ||| enc B) ∧
      (∀ A ⊆ U, ∀ B ⊆ U, enc A = enc B → A = B) ∧
      (∀ A ∈ F, A.card = 7 → enc A = 127 ∨ enc A = 191 ∨ enc A = 223) := by
  classical
  let E := F.filter (fun A => A.card = 7)
  change E.card = 3 at he
  obtain ⟨A,hA⟩ := card_pos.mp (by omega : 0 < E.card)
  have hrem : (E.erase A).card = 2 := by rw [card_erase_of_mem hA,he]
  obtain ⟨B,hB⟩ := card_pos.mp (show 0 < (E.erase A).card by omega)
  have hrem2 : ((E.erase A).erase B).card = 1 := by rw [card_erase_of_mem hB,hrem]
  obtain ⟨C,hC⟩ := card_eq_one.mp hrem2
  have hCmem : C ∈ (E.erase A).erase B := hC.symm ▸ mem_singleton_self _
  obtain ⟨hcB,hC'⟩ := mem_erase.mp hCmem
  obtain ⟨hcA,hCE⟩ := mem_erase.mp hC'
  obtain ⟨hne,hBE⟩ := mem_erase.mp hB
  obtain ⟨hAF,hA7⟩ := mem_filter.mp hA
  obtain ⟨hBF,hB7⟩ := mem_filter.mp hBE
  obtain ⟨hCF,hC7⟩ := mem_filter.mp hCE
  have only7 (W : Finset V) (hW : W ∈ F) (hw7 : W.card = 7) : W = A ∨ W = B ∨ W = C := by
    by_cases ha : W = A
    · exact Or.inl ha
    by_cases hb : W = B
    · exact Or.inr (Or.inl hb)
    have hm : W ∈ (E.erase A).erase B := mem_erase.mpr ⟨hb,
      mem_erase.mpr ⟨ha,mem_filter.mpr ⟨hW,hw7⟩⟩⟩
    rw [hC,mem_singleton] at hm
    exact Or.inr (Or.inr hm)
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
  obtain ⟨c,hc,hCe⟩ := missing (hsub C hCF) hC7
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
  let c' : U := ⟨c,hc⟩
  have hca : c' ≠ a' := fun h => hcA (by
    have e : c = a := congrArg Subtype.val h
    rw [hCe,hAe,e])
  have hcb : c' ≠ b' := fun h => hcB (by
    have e : c = b := congrArg Subtype.val h
    rw [hCe,hBe,e])
  have hc₂a : e₂ c' ≠ 7 := fun h => hca (e₂.injective (h.trans ha₂.symm))
  have hc₂b : e₂ c' ≠ 6 := fun h => hcb (e₂.injective (h.trans hb₂.symm))
  let e₃ := e₂.trans (Equiv.swap (e₂ c') (5 : Fin 8))
  have ha₃ : e₃ a' = 7 := by
    change Equiv.swap (e₂ c') (5 : Fin 8) (e₂ a') = 7
    rw [ha₂,Equiv.swap_apply_of_ne_of_ne hc₂a.symm (by decide)]
  have hb₃ : e₃ b' = 6 := by
    change Equiv.swap (e₂ c') (5 : Fin 8) (e₂ b') = 6
    rw [hb₂,Equiv.swap_apply_of_ne_of_ne hc₂b.symm (by decide)]
  have hc₃ : e₃ c' = 5 := by simp [e₃]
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
  let enc (X : Finset V) := bits (tr X)
  have encRank (X : Finset V) (hX : X ∈ F) : width (enc X) = X.card :=
    (rank_bits _).trans (trcard _ (hsub X hX))
  have rank7 (X : Finset V) (hX : X ∈ F) (hr : X.card = 7) : enc X = 127 ∨ enc X = 191 ∨ enc X = 223 := by
    rcases only7 X hX hr with rfl|rfl|rfl
    · left
      dsimp only [enc]
      rw [hAe,show a = a'.val from rfl,trerase,ha₃]
      decide +kernel
    · right; left
      dsimp only [enc]
      rw [hBe,show b = b'.val from rfl,trerase,hb₃]
      decide +kernel
    · right; right
      dsimp only [enc]
      rw [hCe,show c = c'.val from rfl,trerase,hc₃]
      decide +kernel
  refine ⟨enc,fun A _ => bits_lt (tr A),encRank,?_,?_,rank7⟩
  · intro X Y
    dsimp only [enc]
    rw [trunion,encUnion]
  · intro X hX Y hY he
    exact trinj hX hY (bits_injective he)

#print axioms encode_three_seven_family
end UnionClosedBoundary
