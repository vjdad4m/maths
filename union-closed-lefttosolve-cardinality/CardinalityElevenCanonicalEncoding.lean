import CardinalityFiniteOmissionLP

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 28000000

def elevenSingletonShape : OmissionShape := List.replicate 11 (1,0)

private theorem coatom_audit :
    ∀ a : Fin 2048, a.val∈shapeCoatoms 11 elevenSingletonShape ↔ rank 11 a.val=10 := by
  decide +kernel

private theorem coatom_bound : ∀ a∈shapeCoatoms 11 elevenSingletonShape,a<2048 := by
  decide +kernel

private theorem all_allowed : ∀ a : Fin 2048,allowsShape 11 elevenSingletonShape a.val=true := by
  decide +kernel

/-- All coatoms are present, so the ordinary bit coordinates themselves
give the all-singleton omission profile. -/
noncomputable def elevenCanonicalEncoding
    (F : Finset (Finset (Fin 11))) (top : (univ:Finset (Fin 11))∈F)
    (co : ∀ A : Finset (Fin 11),A.card=10 → A∈F) :
    OmissionShapeEncoding 11 F univ where
  shape := elevenSingletonShape
  size := by decide
  pos := by decide
  order := by decide
  f := code
  bound := code_lt
  rank A _ := by rw [decode_code]
  surj a h := ⟨decode 11 a,subset_univ _,code_decode 11 a h⟩
  join := code_union
  inj _ _ _ _ h := code_injective h
  allowed A _ := all_allowed ⟨code A,code_lt A⟩
  octic := by
    intro a
    constructor
    · intro aC
      have c := (coatom_audit ⟨a,coatom_bound a aC⟩).mp aC
      exact mem_image.mpr ⟨decode 11 a,mem_filter.mpr ⟨co _ c,by simp [rank] at c ⊢; omega⟩,
        code_decode _ _ (coatom_bound a aC)⟩
    · intro aI
      obtain ⟨A,aF,rfl⟩ := mem_image.mp aI
      have h := (mem_filter.mp aF).2
      apply (coatom_audit ⟨code A,code_lt A⟩).mpr
      change (decode 11 (code A)).card=10
      rw [decode_code]
      omega
  known := by
    intro a aK
    rcases List.mem_cons.mp (List.mem_toFinset.mp aK) with h|h
    · have eq : a=2047 := h
      refine mem_image.mpr ⟨univ,top,?_⟩
      rw [eq,←code_decode 11 2047 (by decide)]
      congr 1
    · have c := (coatom_audit ⟨a,coatom_bound a h⟩).mp h
      exact mem_image.mpr ⟨decode 11 a,co _ c,code_decode _ _ (coatom_bound a h)⟩

#print axioms elevenCanonicalEncoding
end UnionClosedBoundary.FiniteMask
