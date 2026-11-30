import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000

private theorem rank11Quick_low : ∀ a : Fin 1024, rank10Quick a.val = rank 11 a.val := by
  decide +kernel

private theorem rank11Quick_high :
    ∀ a : Fin 1024, rank10Quick (1024+a.val) = rank 11 (1024+a.val) := by
  decide +kernel

theorem rank11Quick_eq (a : ℕ) (h : a < 2048) : rank10Quick a = rank 11 a := by
  by_cases lo : a < 1024
  · exact rank11Quick_low ⟨a,lo⟩
  · have hi : a-1024 < 1024 := by omega
    have num : 1024+(a-1024)=a := by omega
    simpa only [num] using rank11Quick_high ⟨a-1024,hi⟩

/-- Word-size rank table instead of constructing eleven-bit finsets
inside the arithmetic kernel replay. -/
def binaryElevenFastLower (mask : ℕ) (L : ShapeLPCombo 11) : ℤ :=
  let t := LPBin.build 11 (sparseCombo L)
  let T := L.filterMap lpScoreRow
  let all := lpWeightSum T
  ∑ a ∈ range 2048, if mask.testBit a then
    let r := rank10Quick a
    min 0 (t.get 11 a + (2*(r:ℤ)+1)*lpMemberWeight T a - ((r:ℤ)+1)*all)
  else 0

theorem binaryElevenFastLower_eq (mask : ℕ) (L : ShapeLPCombo 11) :
    binaryElevenFastLower mask L = binaryGenericLower 11 mask L := by
  unfold binaryElevenFastLower binaryGenericLower
  apply sum_congr rfl
  intro a ha
  rw [rank11Quick_eq a (mem_range.mp ha)]

theorem lpPass_from_elevenFast (s : OmissionShape) (H : List ℕ) (S : List (ℕ×Bool))
    (L : ShapeLPCombo 11) (m : ℕ) (mask : binaryLPSlots 11 s m)
    (legal : L.all (fun p => lpRowLegal H S p.2)=true)
    (gap : lpComboRhs L < binaryElevenFastLower m L) :
    lpPass s H S L :=
  lpPass_from_binaryGeneric s H S L m mask legal (binaryElevenFastLower_eq m L ▸ gap)

#print axioms lpPass_from_elevenFast
end UnionClosedBoundary.FiniteMask
