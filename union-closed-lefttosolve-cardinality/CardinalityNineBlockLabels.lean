import CardinalityNineMask
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Sigma

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

/-- An encoding of all subsets of a nine-point ground set with fixed labels
for any list of disjoint prescribed blocks. -/
theorem encode_nine_mark_blocks
    (U : Finset V) (hU : U.card = 9) {k : ℕ}
    (P : Fin k → Finset V) (B : Fin k → Finset (Fin 9))
    (sub : ∀ i, P i ⊆ U) (same : ∀ i, (P i).card = (B i).card)
    (dis₁ : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (dis₂ : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    ∃ enc : Finset V → ℕ,
      (∀ A, enc A < 512) ∧
      (∀ A ⊆ U, width (enc A) = A.card) ∧
      (∀ x < 512, ∃ A ⊆ U, enc A = x) ∧
      (∀ A B, enc (A ∪ B) = enc A ||| enc B) ∧
      (∀ A ⊆ U, ∀ B ⊆ U, enc A = enc B → A = B) ∧
      (∀ A B, enc (A ∩ B) = enc A &&& enc B) ∧
      (∀ i, enc (P i) = bits (B i)) ∧
      (∀ i, enc (U \ P i) = bits ((univ : Finset (Fin 9)) \ B i)) := by
  classical
  let p : U ≃ Fin 9 := U.equivFinOfCardEq hU
  let e₁ (i : Fin k) : P i ≃ Fin ((P i).card) := (P i).equivFinOfCardEq rfl
  let e₂ (i : Fin k) : B i ≃ Fin ((P i).card) := (B i).equivFinOfCardEq (same i).symm
  let a₁ (x : Σ i : Fin k, Fin ((P i).card)) : V := ((e₁ x.1).symm x.2).val
  let f (x : Σ i : Fin k, Fin ((P i).card)) : Fin 9 :=
    p ⟨a₁ x,sub x.1 ((e₁ x.1).symm x.2).property⟩
  let g (x : Σ i : Fin k, Fin ((P i).card)) : Fin 9 := ((e₂ x.1).symm x.2).val
  have injF : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    have he' : ((e₁ i).symm a).val = ((e₁ j).symm b).val :=
      congrArg Subtype.val (p.injective he)
    have eij : i = j := by
      by_contra h
      exact Finset.disjoint_left.mp (dis₁ i j h) ((e₁ i).symm a).property
        (he'.symm ▸ ((e₁ j).symm b).property)
    subst j
    have eab : a = b := (e₁ i).symm.injective (Subtype.ext he')
    subst b
    rfl
  have injG : Function.Injective g := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    change ((e₂ i).symm a).val = ((e₂ j).symm b).val at he
    have eij : i = j := by
      by_contra h
      exact Finset.disjoint_left.mp (dis₂ i j h) ((e₂ i).symm a).property
        (he.symm ▸ ((e₂ j).symm b).property)
    subst j
    have eab : a = b := (e₂ i).symm.injective (Subtype.ext he)
    subst b
    rfl
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f g injF injG
  let π : U ≃ Fin 9 := p.trans σ
  let H (A : Finset V) : Finset (Fin 9) := (A.subtype (fun v => v ∈ U)).map π.toEmbedding
  let enc (A : Finset V) : ℕ := bits (H A)
  have mh (x : U) (A : Finset V) : π x ∈ H A ↔ x.val ∈ A := by simp [H]
  have rank (S : Finset V) (hS : S ⊆ U) : width (enc S) = S.card := by
    rw [rank_bits,card_map,card_subtype,filter_eq_self.mpr hS]
  have eg (i : Fin k) (y : U) : π y ∈ B i ↔ y.val ∈ P i := by
    constructor
    · intro hh
      let z : Fin ((P i).card) := e₂ i ⟨π y,hh⟩
      have eq : g ⟨i,z⟩ = π y := by simp [g,z]
      have e := hσ ⟨i,z⟩
      change π ⟨a₁ ⟨i,z⟩,_⟩ = g ⟨i,z⟩ at e
      rw [eq] at e
      have he := congrArg Subtype.val (π.injective e)
      exact he ▸ ((e₁ i).symm z).property
    · intro hh
      let z : Fin ((P i).card) := e₁ i ⟨y.val,hh⟩
      have eq : a₁ ⟨i,z⟩ = y.val := by simp [a₁,z]
      have e := hσ ⟨i,z⟩
      change π ⟨a₁ ⟨i,z⟩,_⟩ = g ⟨i,z⟩ at e
      have e' : (⟨a₁ ⟨i,z⟩,sub i ((e₁ i).symm z).property⟩ : U) = y := Subtype.ext eq
      rw [e'] at e
      exact e.symm ▸ ((e₂ i).symm z).property
  have surj (x : ℕ) (hx : x < 512) : ∃ A ⊆ U, enc A = x := by
    let S := U.filter (fun a => ∀ (ha : a ∈ U), π ⟨a,ha⟩ ∈ bitset x)
    have e : H S = bitset x := by
      ext t
      obtain ⟨y,rfl⟩ := π.surjective t
      rw [mh,mem_filter]
      exact ⟨fun c => c.2 y.property,fun h => ⟨y.property,fun _ => h⟩⟩
    refine ⟨S,filter_subset _ _,?_⟩
    change bits (H S) = x
    rw [e]
    exact invBits ⟨x,hx⟩
  refine ⟨enc,fun _ => bits_lt _,rank,surj,?_,?_,?_,?_,?_⟩
  · intro A B
    have e : H (A ∪ B) = H A ∪ H B := by
      ext x
      obtain ⟨y,rfl⟩ := π.surjective x
      simp only [mh,mem_union]
    change bits (H (A ∪ B)) = bits (H A) ||| bits (H B)
    rw [e,bits_union]
  · intro A hA B hB e
    have q := bits_injective e
    ext x
    constructor
    · intro hx
      exact (mh ⟨x,hA hx⟩ B).mp (q ▸ (mh ⟨x,hA hx⟩ A).mpr hx)
    · intro hx
      exact (mh ⟨x,hB hx⟩ A).mp (q.symm ▸ (mh ⟨x,hB hx⟩ B).mpr hx)
  · intro A B
    have e : H (A ∩ B) = H A ∩ H B := by
      ext x
      obtain ⟨y,rfl⟩ := π.surjective x
      simp only [mh,mem_inter]
    have bi : bitset (enc A &&& enc B) = H A ∩ H B := by
      ext i
      have memBits (x : ℕ) : i ∈ bitset x ↔ x.testBit i.val = true := by simp [bitset]
      simp only [memBits,mem_inter,Nat.testBit_and,Bool.and_eq_true,← memBits,enc,bitset_bits]
    have lim : enc A &&& enc B < 512 :=
      (Nat.and_le_left ..).trans_lt (bits_lt _)
    have inv := invBits ⟨_,lim⟩
    change bits (bitset (enc A &&& enc B)) = _ at inv
    rw [bi,← e] at inv
    exact inv
  · intro i
    have e : H (P i) = B i := by
      ext t
      obtain ⟨y,rfl⟩ := π.surjective t
      exact (mh _ _).trans (eg _ _).symm
    change bits (H (P i)) = _
    rw [e]
  · intro i
    have e : H (U \ P i) = univ \ B i := by
      ext t
      obtain ⟨y,rfl⟩ := π.surjective t
      simp [mh,eg,y.property]
    change bits (H (U \ P i)) = _
    rw [e]

#print axioms encode_nine_mark_blocks
end UnionClosedBoundary
