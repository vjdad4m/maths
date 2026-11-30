import CardinalityFiniteOmissionLP

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape)
set_option maxRecDepth 14000
set_option maxHeartbeats 700000

/-- Check the lower row of a certificate in small independent chunks.
This keeps each kernel reduction bounded even for dense linear boards. -/
def lpChunkValue (s : OmissionShape) (L : ShapeLPCombo 10) (i : ℕ) : ℤ :=
  ∑ j ∈ range 16,
    if shapeLPSlot 10 s (16*i+j) then min 0 (lpComboCoeff L (16*i+j)) else 0

theorem lpNetLower_chunks (s : OmissionShape) (L : ShapeLPCombo 10) :
    lpNetLower s L = ∑ i ∈ range 64, lpChunkValue s L i := by
  classical
  let g (a : ℕ) : ℤ := if shapeLPSlot 10 s a then min 0 (lpComboCoeff L a) else 0
  have a : lpNetLower s L = ∑ x ∈ range 1024, g x := by
    unfold lpNetLower
    rw [sum_filter]
    rw [show (2:ℕ)^10 = 1024 by decide]
  rw [a]
  have e : (∑ x ∈ (range 64) ×ˢ (range 16), g (16*x.1+x.2)) =
      ∑ x ∈ range 1024, g x := by
    refine sum_bij (fun p _ => 16*p.1+p.2) ?_ ?_ ?_ (by simp)
    · rintro ⟨i,j⟩ h
      obtain ⟨a,b⟩ := mem_product.mp h
      have u := mem_range.mp a
      have v := mem_range.mp b
      exact mem_range.mpr (by omega)
    · rintro ⟨i,j⟩ hA ⟨k,l⟩ hB eq
      have a := mem_range.mp (mem_product.mp hA).2
      have b := mem_range.mp (mem_product.mp hB).2
      change 16*i+j=16*k+l at eq
      exact Prod.ext (by omega) (by omega)
    · intro j hj
      have h := mem_range.mp hj
      refine ⟨(j/16,j%16),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,?_⟩
      omega
  rw [← e,sum_product]
  rfl

theorem lpPass_from_chunks (s : OmissionShape) (H : List ℕ) (S : List (ℕ×Bool))
    (L : ShapeLPCombo 10) (d : ℕ → ℤ)
    (legal : L.all (fun r => lpRowLegal H S r.2)=true)
    (all : ∀ i : Fin 64, lpChunkValue s L i.val = d i.val)
    (positive : lpComboRhs L < ∑ i ∈ range 64, d i) :
    lpPass s H S L := by
  refine ⟨legal,?_⟩
  rw [lpNetLower_chunks]
  have eq : (∑ i ∈ range 64, lpChunkValue s L i) = ∑ i ∈ range 64,d i :=
    sum_congr rfl (fun i hi => all ⟨i,mem_range.mp hi⟩)
  rwa [eq]

#print axioms lpPass_from_chunks
end UnionClosedBoundary.FiniteMask
