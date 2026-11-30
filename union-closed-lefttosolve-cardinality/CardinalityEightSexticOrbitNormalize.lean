import CardinalityEightSexticOrbitExtend4
import CardinalityEightSexticOrbitExtend5
import CardinalityEightSexticOrbitExtend6
import CardinalityEightSexticOrbitExtend7
import CardinalityEightThreeSexticNumericBridge

namespace UnionClosedBoundary.SexticOrbits
open Finset EightOneSeven TwoSexticQuartics ThreeSexticNormalize FourSexticNormalize

private theorem ascending_four (L : Finset ℕ) (hL : L.card = 4) :
    ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ L = {a,b,c,d} := by
  have ne : L.Nonempty := card_pos.mp (by omega)
  let a := L.min' ne
  have ha : a ∈ L := min'_mem _ _
  have hc : (L.erase a).card = 3 := by rw [card_erase_of_mem ha,hL]
  obtain ⟨b,c,d,hbc,hcd,he⟩ := ascending_three (L.erase a) hc
  have hb : b ∈ L.erase a := he.symm ▸ mem_insert_self ..
  have hab : a < b := lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hb).2) (mem_erase.mp hb).1.symm
  exact ⟨a,b,c,d,hab,hbc,hcd,by rw [← he,insert_erase ha]⟩

private theorem rankSixMask (X : Finset (Fin 8)) (hX : X.card = 6) : bits X ∈ sextics :=
  List.mem_filter.mpr ⟨List.mem_range.mpr (bits_lt _),by rw [rank_bits,hX]; rfl⟩

private theorem four_have_profile (H : Finset (Finset (Fin 8))) (hH : H.card = 4)
    (hh : ∀ A ∈ H, A.card = 6) :
    ∃ σ : Equiv.Perm (Fin 8), ∃ i ∈ indices 4,
      H.image (fun A => bits (A.map σ.toEmbedding)) = profile 4 i := by
  let L := H.image bits
  have lc : L.card = 4 :=
    (card_image_of_injOn (fun A _ B _ e => bits_injective e)).trans hH
  obtain ⟨a,b,c,d,hab,hbc,hcd,he⟩ := ascending_four L lc
  have ar : a ∈ L := he.symm ▸ mem_insert_self ..
  have br : b ∈ L := he.symm ▸ mem_insert_of_mem (mem_insert_self ..)
  have cr : c ∈ L := he.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self ..))
  have dr : d ∈ L := he.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  obtain ⟨A,hA,aE⟩ := mem_image.mp ar
  obtain ⟨B,hB,bE⟩ := mem_image.mp br
  obtain ⟨C,hC,cE⟩ := mem_image.mp cr
  obtain ⟨D,hD,dE⟩ := mem_image.mp dr
  have check := normalized4 a b c d (aE ▸ rankSixMask A (hh A hA))
    (bE ▸ rankSixMask B (hh B hB)) (cE ▸ rankSixMask C (hh C hC))
    (dE ▸ rankSixMask D (hh D hD)) hab hbc hcd
  obtain ⟨σ,hσ⟩ := cert4_of_bijection _ _ _ _ check
  have hg : H = {A,B,C,D} := by
    ext X
    simp only [mem_insert,mem_singleton]
    constructor
    · intro hx
      have hm : bits X ∈ L := mem_image_of_mem _ hx
      rw [he,mem_insert,mem_insert,mem_insert,mem_singleton] at hm
      rcases hm with h|h|h|h
      · exact Or.inl (bits_injective (h.trans aE.symm))
      · exact Or.inr (Or.inl (bits_injective (h.trans bE.symm)))
      · exact Or.inr (Or.inr (Or.inl (bits_injective (h.trans cE.symm))))
      · exact Or.inr (Or.inr (Or.inr (bits_injective (h.trans dE.symm))))
    · rintro (rfl|rfl|rfl|rfl) <;> assumption
  have hs : shape4 (H.image (fun X => bits (X.map σ.toEmbedding))) := by
    rw [hg,image_insert,image_insert,image_insert,image_singleton]
    exact hσ _ _ _ _ aE bE cE dE
  obtain ⟨i,hi,h⟩ := initial _ hs
  exact ⟨σ,i,hi,h⟩

private theorem extend (n i a : ℕ)
    (hl : 4 ≤ n) (hu : n ≤ 7) (hi : i ∈ indices n) (ha : a ∈ sextics)
    (hout : a ∉ profile n i) : extensionCert n i a := by
  rcases (show n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 by omega) with rfl|rfl|rfl|rfl
  · exact allExtend4 _ _ hi ha hout
  · exact allExtend5 _ _ hi ha hout
  · exact allExtend6 _ _ hi ha hout
  · exact allExtend7 _ _ hi ha hout

/-- Add one sextic at a time to normalize its complete collection. Each
transition is a checked relabeling, not a search over union-closed families. -/
theorem finite_normalized (n : ℕ) (H : Finset (Finset (Fin 8))) (hH : H.card = n)
    (hlo : 4 ≤ n) (hhi : n ≤ 8) (hh : ∀ A ∈ H, A.card = 6) :
    ∃ σ : Equiv.Perm (Fin 8), ∃ i ∈ indices n,
      H.image (fun A => bits (A.map σ.toEmbedding)) = profile n i := by
  classical
  induction n using Nat.strong_induction_on generalizing H with
  | h n ih =>
    by_cases n4 : n = 4
    · rw [n4]
      exact four_have_profile H (hH.trans n4) hh
    obtain ⟨A,hA⟩ := card_pos.mp (show 0 < H.card by omega)
    let G := H.erase A
    have hG : G.card = n-1 := by rw [card_erase_of_mem hA,hH]
    obtain ⟨σ,i,hi,hprofile⟩ := ih (n-1) (by omega) G hG (by omega) (by omega)
      (fun B hb => hh B (mem_erase.mp hb).2)
    let a := bits (A.map σ.toEmbedding)
    have ha : a ∈ sextics := rankSixMask _ (by rw [card_map,hh A hA])
    have hout : a ∉ profile (n-1) i := by
      rw [← hprofile]
      intro hm
      obtain ⟨B,hB,he⟩ := mem_image.mp hm
      have eq : B = A := map_injective _ (bits_injective he)
      exact (mem_erase.mp hB).1 eq
    obtain ⟨τ,j,hj,himage,hcode⟩ := applyExtension _ _ _
      (extend (n-1) i a (by omega) (by omega) hi ha hout)
    have hN : n-1+1 = n := by omega
    have hEq : H.image (fun X => bits (X.map σ.toEmbedding)) = insert a (profile (n-1) i) := by
      have eH : H = insert A G := (insert_erase hA).symm
      calc
        _ = (insert A G).image (fun X => bits (X.map σ.toEmbedding)) :=
          congrArg (fun K => K.image (fun X => bits (X.map σ.toEmbedding))) eH
        _ = _ := by rw [image_insert,hprofile]
    refine ⟨σ.trans τ,j,by rwa [hN] at hj,?_⟩
    have hMap (X : Finset (Fin 8)) :
        bits (X.map (σ.trans τ).toEmbedding) =
          pmask (extendPerm (n-1) i a) (bits (X.map σ.toEmbedding)) := by
      have hh := hcode (X.map σ.toEmbedding)
      rw [map_map] at hh
      exact hh
    conv_lhs => congr; ext X; rw [hMap X]
    change H.image (pmask (extendPerm (n-1) i a) ∘ fun X => bits (X.map σ.toEmbedding)) = _
    rw [← image_image,hEq]
    simpa only [hN] using himage

#print axioms finite_normalized
end UnionClosedBoundary.SexticOrbits
