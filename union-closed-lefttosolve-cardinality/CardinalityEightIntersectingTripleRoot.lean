import CardinalityEightIntersectingTripleBoard
import CardinalityEightEncodeMarkedTriples

namespace UnionClosedBoundary
open Finset EightOneSeven
variable {V : Type*} [DecidableEq V]

/-- A shared point in any intersecting family of seventeen triples on eight points. -/
theorem eight_intersecting_triples_large_common_point (T : Finset (Finset V)) (U : Finset V)
    (hU : U.card = 8) (hT : 17 ≤ T.card)
    (hsub : ∀ A ∈ T, A ⊆ U ∧ A.card = 3)
    (hi : ∀ A ∈ T, ∀ B ∈ T, (A ∩ B).Nonempty) :
    ∃ x ∈ U, ∀ A ∈ T, x ∈ A := by
  classical
  have hpair : ∃ A ∈ T, ∃ B ∈ T, (A ∩ B).card = 1 := by
    by_contra! hn
    have hh (A : Finset V) (hA : A ∈ T) (B : Finset V) (hB : B ∈ T) :
        2 ≤ (A ∩ B).card := by
      have h := card_pos.mpr (hi A hA B hB)
      have hz := hn A hA B hB
      omega
    have h := eight_two_intersecting_triples_le_six T U hU hsub hh
    omega
  obtain ⟨A,hA,B,hB,hI⟩ := hpair
  obtain ⟨enc,x,hx,hencA,hencB,hEnc,hinj,hroot,hInter⟩ := encode_marked_triples U A B hU
    (hsub A hA).1 (hsub B hB).1 (hsub A hA).2 (hsub B hB).2 hI
  let M := T.image enc
  have hm : M.card = T.card := card_image_of_injOn
    (fun A hA B hB h => hinj A (hsub _ hA).1 B (hsub _ hB).1 h)
  have hw (a : ℕ) (ha : a ∈ M) : a < 256 ∧ width a = 3 := by
    obtain ⟨C,hC,rfl⟩ := mem_image.mp ha
    exact ⟨(hEnc C (hsub C hC).1).1,(hEnc C (hsub C hC).1).2.trans (hsub C hC).2⟩
  have hg (a : ℕ) (ha : a ∈ M) (b : ℕ) (hb : b ∈ M) :
      EightTripleIntersection.edge a b = true := by
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
    have h := hInter A (hsub A hA).1 B (hsub B hB).1 (hi A hA B hB)
    simp [EightTripleIntersection.edge,h]
  have h := EightTripleIntersection.no_missing_root M (hm.symm ▸ hT) hw
    (mem_image.mpr ⟨A,hA,hencA⟩) (mem_image.mpr ⟨B,hB,hencB⟩) hg
  refine ⟨x,hx,fun C hC => (hroot C).mp (h (enc C) (mem_image.mpr ⟨C,hC,rfl⟩))⟩

#print axioms eight_intersecting_triples_large_common_point
end UnionClosedBoundary
