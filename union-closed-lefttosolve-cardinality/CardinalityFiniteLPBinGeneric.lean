import CardinalityTenLPBinCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 24000

/-- Generic exact sparse accumulation, using a bit mask for the eligible slots. -/
def binaryLPSlots (n : ℕ) (s : OmissionShape) (m : ℕ) : Prop :=
  ∀ a : Fin (2^n), m.testBit a.val = shapeLPSlot n s a.val

instance (n : ℕ) (s : OmissionShape) (m : ℕ) : Decidable (binaryLPSlots n s m) := by
  unfold binaryLPSlots
  infer_instance

def binaryGenericLower (n m : ℕ) (L : ShapeLPCombo n) : ℤ :=
  let t := LPBin.build n (sparseCombo L)
  let dense := L.filterMap lpScoreRow
  let tot := lpWeightSum dense
  ∑ a ∈ range (2^n), if m.testBit a then
    let r := rank n a
    min 0 (t.get n a + (2*(r:ℤ)+1)*lpMemberWeight dense a - ((r:ℤ)+1)*tot)
  else 0

theorem binaryGenericLower_eq {n m : ℕ} (s : OmissionShape) (L : ShapeLPCombo n)
    (h : binaryLPSlots n s m) :
    binaryGenericLower n m L = lpNetLower s L := by
  unfold binaryGenericLower lpNetLower
  rw [sum_filter]
  apply sum_congr rfl
  intro a ha
  have b := mem_range.mp ha
  rw [show m.testBit a = shapeLPSlot n s a from h ⟨a,b⟩]
  congr 1
  rw [LPBin.get_build _ _ _ b,lpCombo_sparse_dense L]

theorem lpPass_from_binaryGeneric {n : ℕ} (s : OmissionShape) (H : List ℕ) (S : List (ℕ×Bool))
    (L : ShapeLPCombo n) (m : ℕ) (h : binaryLPSlots n s m)
    (legal : L.all (fun p => lpRowLegal H S p.2)=true)
    (gap : lpComboRhs L < binaryGenericLower n m L) :
    lpPass s H S L :=
  ⟨legal,(binaryGenericLower_eq s L h) ▸ gap⟩

#print axioms lpPass_from_binaryGeneric
end UnionClosedBoundary.FiniteMask
