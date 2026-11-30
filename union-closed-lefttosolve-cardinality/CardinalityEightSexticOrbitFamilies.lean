import CardinalityEightSexticOrbitNormalize

namespace UnionClosedBoundary
open Finset EightOneSeven TwoSexticQuartics ThreeSexticNormalize SexticOrbits
variable {V : Type*} [DecidableEq V]

private theorem inverse :
    ∀ a : Fin 256, bits (bitset a.val) = a.val := by decide +kernel

private theorem bits_join (A B : Finset (Fin 8)) : bits (A ∪ B) = bits A ||| bits B := by
  have h := inverse ⟨_,Nat.or_lt_two_pow (n := 8) (bits_lt A) (bits_lt B)⟩
  simpa only [bitset_union,bitset_bits] using h

/-- Encode an arbitrary eight-point family while keeping the orbit
of its entire collection of sextics. -/
theorem encode_sextic_orbit_family
    (F : Finset (Finset V)) (U : Finset V) (n : ℕ)
    (hU : U.card = 8) (hsub : ∀ A ∈ F, A ⊆ U)
    (hs : (F.filter (fun A => A.card = 6)).card = n)
    (hlo : 4 ≤ n) (hhi : n ≤ 8) :
    ∃ enc : Finset V → ℕ, ∃ i ∈ indices n,
      (∀ A ∈ F, enc A < 256) ∧
      (∀ A ∈ F, width (enc A) = A.card) ∧
      (∀ A B, enc (A ∪ B) = enc A ||| enc B) ∧
      (∀ A ⊆ U, ∀ B ⊆ U, enc A = enc B → A = B) ∧
      (F.filter (fun A => A.card = 6)).image enc = profile n i ∧
      (∀ j : Fin 8, ∃ x ∈ U, ∀ A ∈ F, (enc A).testBit j.val = true ↔ x ∈ A) := by
  classical
  let S := F.filter (fun A => A.card = 6)
  change S.card = n at hs
  let p : U ≃ Fin 8 := U.equivFinOfCardEq hU
  let f₀ (A : Finset V) : Finset (Fin 8) := (A.subtype (fun a => a ∈ U)).map p.toEmbedding
  have f0m (a : U) (A : Finset V) : p a ∈ f₀ A ↔ a.val ∈ A := by simp [f₀]
  have f0c (A : Finset V) (ha : A ⊆ U) : (f₀ A).card = A.card := by
    rw [card_map,card_subtype,filter_eq_self.mpr ha]
  let S8 := S.image f₀
  have inj₀ (A B : Finset V) (ha : A ⊆ U) (hb : B ⊆ U) (hh : f₀ A = f₀ B) : A = B := by
    ext x
    constructor
    · intro hx
      exact (f0m ⟨x,ha hx⟩ B).mp (hh ▸ (f0m ⟨x,ha hx⟩ A).mpr hx)
    · intro hx
      exact (f0m ⟨x,hb hx⟩ A).mp (hh.symm ▸ (f0m ⟨x,hb hx⟩ B).mpr hx)
  have split (A : Finset V) (ha : A ∈ S) : A ⊆ U ∧ A.card = 6 :=
    ⟨hsub _ (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have nc : S8.card = n := (card_image_of_injOn
    (fun A ha B hb hh => inj₀ A B (split _ ha).1 (split _ hb).1 hh)).trans hs
  have rank6 (A : Finset (Fin 8)) (ha : A ∈ S8) : A.card = 6 := by
    obtain ⟨B,hB,rfl⟩ := mem_image.mp ha
    exact (f0c _ (split _ hB).1).trans (split _ hB).2
  obtain ⟨σ,i,hi,hprofile⟩ := finite_normalized n S8 nc hlo hhi rank6
  let f (A : Finset V) := (f₀ A).map σ.toEmbedding
  let enc (A : Finset V) := bits (f A)
  have memf (a : U) (A : Finset V) : σ (p a) ∈ f A ↔ a.val ∈ A := by simp [f,f0m]
  have rank (A : Finset V) (hA : A ⊆ U) : width (enc A) = A.card := by
    rw [rank_bits,card_map,f0c _ hA]
  have join (A B : Finset V) : enc (A ∪ B) = enc A ||| enc B := by
    have hi : f (A ∪ B) = f A ∪ f B := by
      ext x
      obtain ⟨y,rfl⟩ := σ.surjective x
      obtain ⟨a,rfl⟩ := p.surjective y
      simp only [memf,mem_union]
    change bits (f (A ∪ B)) = bits (f A) ||| bits (f B)
    rw [hi,bits_join]
  have inj (A B : Finset V) (hA : A ⊆ U) (hB : B ⊆ U) (hh : enc A = enc B) : A = B := by
    have e := bits_injective hh
    ext t
    constructor
    · intro ht
      exact (memf ⟨t,hA ht⟩ B).mp (e ▸ (memf ⟨t,hA ht⟩ A).mpr ht)
    · intro ht
      exact (memf ⟨t,hB ht⟩ A).mp (e.symm ▸ (memf ⟨t,hB ht⟩ B).mpr ht)
  have shape : S.image enc = profile n i := by
    rw [← hprofile]
    change S.image enc = (S.image f₀).image (fun A => bits (A.map σ.toEmbedding))
    rw [image_image]
    rfl
  refine ⟨enc,i,hi,fun A _ => bits_lt (f A),fun A hA => rank A (hsub A hA),join,
    (fun A ha B hb eq => inj A B ha hb eq),shape,?_⟩
  intro i
  obtain ⟨j,rfl⟩ := σ.surjective i
  obtain ⟨x,rfl⟩ := p.surjective j
  refine ⟨x,x.property,?_⟩
  intro A _
  have h : (σ (p x) ∈ bitset (enc A)) ↔ x.val ∈ A := by
    change σ (p x) ∈ bitset (bits (f A)) ↔ x.val ∈ A
    rw [bitset_bits]
    exact memf x A
  simpa only [bitset,mem_filter,mem_univ,true_and] using h

#print axioms encode_sextic_orbit_family
end UnionClosedBoundary
