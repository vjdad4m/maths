import CardinalityTenOrbitCert125Data
import CardinalityTenOrbitCert125Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim125_5 : List ℤ := [-2, -6, -7, -16, -7, -15, -16, -22, -7, -15, -15, -22, -15, -21, -21, -14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2]
private theorem lpChunk125_5_0 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 0 = (-2:ℤ) := by decide +kernel
private theorem lpChunk125_5_1 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 1 = (-6:ℤ) := by decide +kernel
private theorem lpChunk125_5_2 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 2 = (-7:ℤ) := by decide +kernel
private theorem lpChunk125_5_3 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 3 = (-16:ℤ) := by decide +kernel
private theorem lpChunk125_5_4 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 4 = (-7:ℤ) := by decide +kernel
private theorem lpChunk125_5_5 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 5 = (-15:ℤ) := by decide +kernel
private theorem lpChunk125_5_6 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 6 = (-16:ℤ) := by decide +kernel
private theorem lpChunk125_5_7 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 7 = (-22:ℤ) := by decide +kernel
private theorem lpChunk125_5_8 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 8 = (-7:ℤ) := by decide +kernel
private theorem lpChunk125_5_9 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 9 = (-15:ℤ) := by decide +kernel
private theorem lpChunk125_5_10 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 10 = (-15:ℤ) := by decide +kernel
private theorem lpChunk125_5_11 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 11 = (-22:ℤ) := by decide +kernel
private theorem lpChunk125_5_12 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 12 = (-15:ℤ) := by decide +kernel
private theorem lpChunk125_5_13 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 13 = (-21:ℤ) := by decide +kernel
private theorem lpChunk125_5_14 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 14 = (-21:ℤ) := by decide +kernel
private theorem lpChunk125_5_15 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 15 = (-14:ℤ) := by decide +kernel
private theorem lpChunk125_5_16 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_17 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_18 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_19 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_20 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_21 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_22 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_23 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_24 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_25 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_26 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_27 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_28 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_29 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_30 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_31 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_32 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_33 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_34 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_35 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_36 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_37 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_38 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_39 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_40 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_41 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_42 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_43 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_44 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_45 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_46 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_47 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_48 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_49 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_50 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_51 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_52 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_53 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_54 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_55 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_56 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_57 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_58 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_59 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_60 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_61 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_62 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk125_5_63 : lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 63 = (-2:ℤ) := by decide +kernel
private theorem lpAll125_5 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask125 lpCombo125_5 j.val = lpChunkClaim125_5[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk125_5_0
  · exact lpChunk125_5_1
  · exact lpChunk125_5_2
  · exact lpChunk125_5_3
  · exact lpChunk125_5_4
  · exact lpChunk125_5_5
  · exact lpChunk125_5_6
  · exact lpChunk125_5_7
  · exact lpChunk125_5_8
  · exact lpChunk125_5_9
  · exact lpChunk125_5_10
  · exact lpChunk125_5_11
  · exact lpChunk125_5_12
  · exact lpChunk125_5_13
  · exact lpChunk125_5_14
  · exact lpChunk125_5_15
  · exact lpChunk125_5_16
  · exact lpChunk125_5_17
  · exact lpChunk125_5_18
  · exact lpChunk125_5_19
  · exact lpChunk125_5_20
  · exact lpChunk125_5_21
  · exact lpChunk125_5_22
  · exact lpChunk125_5_23
  · exact lpChunk125_5_24
  · exact lpChunk125_5_25
  · exact lpChunk125_5_26
  · exact lpChunk125_5_27
  · exact lpChunk125_5_28
  · exact lpChunk125_5_29
  · exact lpChunk125_5_30
  · exact lpChunk125_5_31
  · exact lpChunk125_5_32
  · exact lpChunk125_5_33
  · exact lpChunk125_5_34
  · exact lpChunk125_5_35
  · exact lpChunk125_5_36
  · exact lpChunk125_5_37
  · exact lpChunk125_5_38
  · exact lpChunk125_5_39
  · exact lpChunk125_5_40
  · exact lpChunk125_5_41
  · exact lpChunk125_5_42
  · exact lpChunk125_5_43
  · exact lpChunk125_5_44
  · exact lpChunk125_5_45
  · exact lpChunk125_5_46
  · exact lpChunk125_5_47
  · exact lpChunk125_5_48
  · exact lpChunk125_5_49
  · exact lpChunk125_5_50
  · exact lpChunk125_5_51
  · exact lpChunk125_5_52
  · exact lpChunk125_5_53
  · exact lpChunk125_5_54
  · exact lpChunk125_5_55
  · exact lpChunk125_5_56
  · exact lpChunk125_5_57
  · exact lpChunk125_5_58
  · exact lpChunk125_5_59
  · exact lpChunk125_5_60
  · exact lpChunk125_5_61
  · exact lpChunk125_5_62
  · exact lpChunk125_5_63
def lpNode125_5 : ShapeUnsat 10 tenOrbitShape125 lpAssume125_5 := .leaf lpCombo125_5
  (lpPass_from_cached_chunks tenOrbitShape125 (shapeKnown 10 tenOrbitShape125) lpAssume125_5 lpCombo125_5 tenOrbitSlotMask125 tenOrbitSlotMask125_checked (fun j => lpChunkClaim125_5[j]!)
    (by decide +kernel) lpAll125_5 (by decide +kernel))

#print axioms lpNode125_5

end UnionClosedBoundary.FiniteMask
