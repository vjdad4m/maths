import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_39 : List ℤ := [-9, 0, 0, 0, -38, 0, -10, 0, 0, 0, 0, 0, -5, 0, -4, 0, -26, 0, 0, 0, -78, 0, -24, 0, -4, 0, -1, 0, -18, 0, -14, 0, -26, 0, 0, 0, -78, 0, -23, 0, -4, 0, -1, 0, -17, 0, -14, 0, -55, 0, -3, 0, -134, 0, -49, 0, -21, 0, -1, 0, -41, 0, -31, -43]
private theorem lpChunk35_39_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 0 = (-9:ℤ) := by decide +kernel
private theorem lpChunk35_39_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 4 = (-38:ℤ) := by decide +kernel
private theorem lpChunk35_39_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 6 = (-10:ℤ) := by decide +kernel
private theorem lpChunk35_39_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 12 = (-5:ℤ) := by decide +kernel
private theorem lpChunk35_39_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 14 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_39_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 16 = (-26:ℤ) := by decide +kernel
private theorem lpChunk35_39_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 20 = (-78:ℤ) := by decide +kernel
private theorem lpChunk35_39_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 22 = (-24:ℤ) := by decide +kernel
private theorem lpChunk35_39_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 24 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_39_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 26 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_39_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 28 = (-18:ℤ) := by decide +kernel
private theorem lpChunk35_39_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 30 = (-14:ℤ) := by decide +kernel
private theorem lpChunk35_39_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 32 = (-26:ℤ) := by decide +kernel
private theorem lpChunk35_39_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 36 = (-78:ℤ) := by decide +kernel
private theorem lpChunk35_39_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 38 = (-23:ℤ) := by decide +kernel
private theorem lpChunk35_39_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 40 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_39_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 42 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_39_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 44 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_39_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 46 = (-14:ℤ) := by decide +kernel
private theorem lpChunk35_39_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 48 = (-55:ℤ) := by decide +kernel
private theorem lpChunk35_39_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 50 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_39_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 52 = (-134:ℤ) := by decide +kernel
private theorem lpChunk35_39_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 54 = (-49:ℤ) := by decide +kernel
private theorem lpChunk35_39_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 56 = (-21:ℤ) := by decide +kernel
private theorem lpChunk35_39_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 58 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_39_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 60 = (-41:ℤ) := by decide +kernel
private theorem lpChunk35_39_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_39_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 62 = (-31:ℤ) := by decide +kernel
private theorem lpChunk35_39_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 63 = (-43:ℤ) := by decide +kernel
private theorem lpAll35_39 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_39 j.val = lpChunkClaim35_39[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_39_0
  · exact lpChunk35_39_1
  · exact lpChunk35_39_2
  · exact lpChunk35_39_3
  · exact lpChunk35_39_4
  · exact lpChunk35_39_5
  · exact lpChunk35_39_6
  · exact lpChunk35_39_7
  · exact lpChunk35_39_8
  · exact lpChunk35_39_9
  · exact lpChunk35_39_10
  · exact lpChunk35_39_11
  · exact lpChunk35_39_12
  · exact lpChunk35_39_13
  · exact lpChunk35_39_14
  · exact lpChunk35_39_15
  · exact lpChunk35_39_16
  · exact lpChunk35_39_17
  · exact lpChunk35_39_18
  · exact lpChunk35_39_19
  · exact lpChunk35_39_20
  · exact lpChunk35_39_21
  · exact lpChunk35_39_22
  · exact lpChunk35_39_23
  · exact lpChunk35_39_24
  · exact lpChunk35_39_25
  · exact lpChunk35_39_26
  · exact lpChunk35_39_27
  · exact lpChunk35_39_28
  · exact lpChunk35_39_29
  · exact lpChunk35_39_30
  · exact lpChunk35_39_31
  · exact lpChunk35_39_32
  · exact lpChunk35_39_33
  · exact lpChunk35_39_34
  · exact lpChunk35_39_35
  · exact lpChunk35_39_36
  · exact lpChunk35_39_37
  · exact lpChunk35_39_38
  · exact lpChunk35_39_39
  · exact lpChunk35_39_40
  · exact lpChunk35_39_41
  · exact lpChunk35_39_42
  · exact lpChunk35_39_43
  · exact lpChunk35_39_44
  · exact lpChunk35_39_45
  · exact lpChunk35_39_46
  · exact lpChunk35_39_47
  · exact lpChunk35_39_48
  · exact lpChunk35_39_49
  · exact lpChunk35_39_50
  · exact lpChunk35_39_51
  · exact lpChunk35_39_52
  · exact lpChunk35_39_53
  · exact lpChunk35_39_54
  · exact lpChunk35_39_55
  · exact lpChunk35_39_56
  · exact lpChunk35_39_57
  · exact lpChunk35_39_58
  · exact lpChunk35_39_59
  · exact lpChunk35_39_60
  · exact lpChunk35_39_61
  · exact lpChunk35_39_62
  · exact lpChunk35_39_63
def lpNode35_39 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_39 := .leaf lpCombo35_39
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_39 lpCombo35_39 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_39[j]!)
    (by decide +kernel) lpAll35_39 (by decide +kernel))

#print axioms lpNode35_39

end UnionClosedBoundary.FiniteMask
