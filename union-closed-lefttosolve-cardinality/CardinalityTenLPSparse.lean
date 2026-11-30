import CardinalityTenLPChunks

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape)

def lpRowTouches {n : ℕ} (i : ℕ) : ShapeLPRow n → Bool
  | .unit a | .known a | .fixed a _ => a / 16 == i
  | .union a b => a / 16 == i || b / 16 == i || (a ||| b) / 16 == i
  | .score _ => true

theorem lpRowCoeff_eq_zero_of_not_touches {n i a : ℕ} (r : ShapeLPRow n)
    (ha : a / 16 = i) (h : lpRowTouches i r = false) : lpRowCoeff r a = 0 := by
  cases r <;> simp_all [lpRowTouches, lpRowCoeff, indicator, Bool.or_eq_false_iff]
  · rename_i b
    intro e
    subst b
    contradiction
  · rename_i b c
    obtain ⟨⟨hb,hc⟩,hbc⟩ := h
    have ne (x : ℕ) (hx : ¬ x / 16 = i) : ¬ x = a :=
      fun e => hx ((congrArg (fun t : ℕ => t / 16) e).trans ha)
    simp [ne b hb, ne c hc, ne (b ||| c) hbc]
  · rename_i b
    intro e
    subst b
    contradiction
  · rename_i b v
    have ne : ¬ b = a := fun e => h ((congrArg (fun t : ℕ => t / 16) e).trans ha)
    cases v <;> simp [ne]

theorem lpComboCoeff_filter_touches {n i a : ℕ} (L : ShapeLPCombo n) (ha : a / 16 = i) :
    lpComboCoeff (L.filter (fun r => lpRowTouches i r.2)) a = lpComboCoeff L a := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    cases h : lpRowTouches i p.2
    · have z := lpRowCoeff_eq_zero_of_not_touches p.2 ha h
      simpa [List.filter_cons, h, lpComboCoeff, z] using ih
    · simpa [List.filter_cons, h, lpComboCoeff] using congrArg
        (fun t : ℤ => (p.1 : ℤ) * lpRowCoeff p.2 a + t) ih

def lpSparseChunkValue (s : OmissionShape) (L : ShapeLPCombo 10) (i : ℕ) : ℤ :=
  let L' := L.filter (fun r => lpRowTouches i r.2)
  ∑ j ∈ range 16,
    if shapeLPSlot 10 s (16*i+j) then min 0 (lpComboCoeff L' (16*i+j)) else 0

theorem lpSparseChunkValue_eq (s : OmissionShape) (L : ShapeLPCombo 10) (i : ℕ) :
    lpSparseChunkValue s L i = lpChunkValue s L i := by
  unfold lpSparseChunkValue lpChunkValue
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  rw [lpComboCoeff_filter_touches L (i := i) (by omega : (16*i+j)/16=i)]

theorem lpPass_from_sparse_chunks (s : OmissionShape) (H : List ℕ) (S : List (ℕ×Bool))
    (L : ShapeLPCombo 10) (d : ℕ → ℤ)
    (legal : L.all (fun r => lpRowLegal H S r.2)=true)
    (all : ∀ i : Fin 64, lpSparseChunkValue s L i.val = d i.val)
    (positive : lpComboRhs L < ∑ i ∈ range 64, d i) :
    lpPass s H S L := by
  refine lpPass_from_chunks s H S L d legal ?_ positive
  intro i
  rw [← lpSparseChunkValue_eq]
  exact all i

#print axioms lpPass_from_sparse_chunks
end UnionClosedBoundary.FiniteMask
