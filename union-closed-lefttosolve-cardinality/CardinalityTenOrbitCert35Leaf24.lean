import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_24 : List ℤ := [-31, 0, -53, 0, -50, 0, -43, 0, -46, 0, -38, 0, -38, 0, -21, 0, -46, 0, -31, 0, -38, 0, -17, 0, -30, 0, -8, 0, -8, 0, 0, 0, -39, 0, -30, 0, -29, 0, -9, 0, -22, 0, -6, 0, -5, 0, 0, 0, -22, 0, -5, 0, -5, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0]
private theorem lpChunk35_24_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 0 = (-31:ℤ) := by decide +kernel
private theorem lpChunk35_24_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 2 = (-53:ℤ) := by decide +kernel
private theorem lpChunk35_24_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 4 = (-50:ℤ) := by decide +kernel
private theorem lpChunk35_24_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 6 = (-43:ℤ) := by decide +kernel
private theorem lpChunk35_24_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 8 = (-46:ℤ) := by decide +kernel
private theorem lpChunk35_24_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 10 = (-38:ℤ) := by decide +kernel
private theorem lpChunk35_24_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 12 = (-38:ℤ) := by decide +kernel
private theorem lpChunk35_24_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 14 = (-21:ℤ) := by decide +kernel
private theorem lpChunk35_24_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 16 = (-46:ℤ) := by decide +kernel
private theorem lpChunk35_24_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 18 = (-31:ℤ) := by decide +kernel
private theorem lpChunk35_24_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 20 = (-38:ℤ) := by decide +kernel
private theorem lpChunk35_24_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 22 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_24_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 24 = (-30:ℤ) := by decide +kernel
private theorem lpChunk35_24_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 26 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_24_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 28 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_24_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 32 = (-39:ℤ) := by decide +kernel
private theorem lpChunk35_24_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 34 = (-30:ℤ) := by decide +kernel
private theorem lpChunk35_24_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 36 = (-29:ℤ) := by decide +kernel
private theorem lpChunk35_24_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 38 = (-9:ℤ) := by decide +kernel
private theorem lpChunk35_24_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 40 = (-22:ℤ) := by decide +kernel
private theorem lpChunk35_24_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 42 = (-6:ℤ) := by decide +kernel
private theorem lpChunk35_24_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 44 = (-5:ℤ) := by decide +kernel
private theorem lpChunk35_24_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 48 = (-22:ℤ) := by decide +kernel
private theorem lpChunk35_24_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 50 = (-5:ℤ) := by decide +kernel
private theorem lpChunk35_24_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 52 = (-5:ℤ) := by decide +kernel
private theorem lpChunk35_24_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 56 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_24_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_24_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 63 = (0:ℤ) := by decide +kernel
private theorem lpAll35_24 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_24 j.val = lpChunkClaim35_24[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_24_0
  · exact lpChunk35_24_1
  · exact lpChunk35_24_2
  · exact lpChunk35_24_3
  · exact lpChunk35_24_4
  · exact lpChunk35_24_5
  · exact lpChunk35_24_6
  · exact lpChunk35_24_7
  · exact lpChunk35_24_8
  · exact lpChunk35_24_9
  · exact lpChunk35_24_10
  · exact lpChunk35_24_11
  · exact lpChunk35_24_12
  · exact lpChunk35_24_13
  · exact lpChunk35_24_14
  · exact lpChunk35_24_15
  · exact lpChunk35_24_16
  · exact lpChunk35_24_17
  · exact lpChunk35_24_18
  · exact lpChunk35_24_19
  · exact lpChunk35_24_20
  · exact lpChunk35_24_21
  · exact lpChunk35_24_22
  · exact lpChunk35_24_23
  · exact lpChunk35_24_24
  · exact lpChunk35_24_25
  · exact lpChunk35_24_26
  · exact lpChunk35_24_27
  · exact lpChunk35_24_28
  · exact lpChunk35_24_29
  · exact lpChunk35_24_30
  · exact lpChunk35_24_31
  · exact lpChunk35_24_32
  · exact lpChunk35_24_33
  · exact lpChunk35_24_34
  · exact lpChunk35_24_35
  · exact lpChunk35_24_36
  · exact lpChunk35_24_37
  · exact lpChunk35_24_38
  · exact lpChunk35_24_39
  · exact lpChunk35_24_40
  · exact lpChunk35_24_41
  · exact lpChunk35_24_42
  · exact lpChunk35_24_43
  · exact lpChunk35_24_44
  · exact lpChunk35_24_45
  · exact lpChunk35_24_46
  · exact lpChunk35_24_47
  · exact lpChunk35_24_48
  · exact lpChunk35_24_49
  · exact lpChunk35_24_50
  · exact lpChunk35_24_51
  · exact lpChunk35_24_52
  · exact lpChunk35_24_53
  · exact lpChunk35_24_54
  · exact lpChunk35_24_55
  · exact lpChunk35_24_56
  · exact lpChunk35_24_57
  · exact lpChunk35_24_58
  · exact lpChunk35_24_59
  · exact lpChunk35_24_60
  · exact lpChunk35_24_61
  · exact lpChunk35_24_62
  · exact lpChunk35_24_63
def lpNode35_24 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_24 := .leaf lpCombo35_24
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_24 lpCombo35_24 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_24[j]!)
    (by decide +kernel) lpAll35_24 (by decide +kernel))

#print axioms lpNode35_24

end UnionClosedBoundary.FiniteMask
