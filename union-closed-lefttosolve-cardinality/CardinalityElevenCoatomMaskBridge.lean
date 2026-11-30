import CardinalityElevenCanonicalEncoding
import CardinalityFiniteDenseProofTree

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask

theorem dense_canonical_eleven_score
    (F : Finset (Finset (Fin 11))) (top : (univ:Finset (Fin 11))∈F)
    (co : ∀ A : Finset (Fin 11),A.card=10 → A∈F)
    (closed : ∀ A∈F,∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card)
    (S : List (ℕ×Bool)) (P : DenseShapeUnsat 11 elevenSingletonShape S)
    (fixed : ∀ a b,(a,b)∈S → a<2048 ∧ (decode 11 a∈F ↔ b=true)) :
    ∃ x : Fin 11, 0≤score F x := by
  classical
  by_contra! neg
  refine denseShapeUnsat_sound F univ (fun _ _ => subset_univ _) closed hmin _ _ neg P
    (elevenCanonicalEncoding F top co) rfl ?_
  intro a b h
  obtain ⟨bound,mem⟩ := fixed a b h
  have im : a∈F.image code ↔ decode 11 a∈F := by
    constructor
    · rintro im
      obtain ⟨A,aF,e⟩ := mem_image.mp im
      rw [←e,decode_code]
      exact aF
    · intro m
      exact mem_image.mpr ⟨_,m,code_decode 11 a bound⟩
  change (if a∈F.image code then (1:ℤ) else 0)=(if b then 1 else 0)
  cases b <;> simp_all

#print axioms dense_canonical_eleven_score
end UnionClosedBoundary.FiniteMask
