import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_8 : List ℤ := [-6, 0, -11, 0, -14, 0, -12, 0, -14, 0, -12, 0, -15, 0, -9, 0, -14, 0, -12, 0, -15, 0, -9, 0, -15, 0, -9, 0, -17, 0, -4, 0, -14, 0, -12, 0, -15, 0, -9, 0, -15, 0, -9, 0, -17, 0, -4, 0, -15, 0, -9, 0, -17, 0, -4, 0, -16, 0, -5, 0, -8, 0, -4, 0]
private theorem lpChunk35_8_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 0 = (-6:ℤ) := by decide +kernel
private theorem lpChunk35_8_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 2 = (-11:ℤ) := by decide +kernel
private theorem lpChunk35_8_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 4 = (-14:ℤ) := by decide +kernel
private theorem lpChunk35_8_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 6 = (-12:ℤ) := by decide +kernel
private theorem lpChunk35_8_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 8 = (-14:ℤ) := by decide +kernel
private theorem lpChunk35_8_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 10 = (-12:ℤ) := by decide +kernel
private theorem lpChunk35_8_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 12 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_8_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 14 = (-9:ℤ) := by decide +kernel
private theorem lpChunk35_8_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 16 = (-14:ℤ) := by decide +kernel
private theorem lpChunk35_8_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 18 = (-12:ℤ) := by decide +kernel
private theorem lpChunk35_8_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 20 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_8_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 22 = (-9:ℤ) := by decide +kernel
private theorem lpChunk35_8_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 24 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_8_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 26 = (-9:ℤ) := by decide +kernel
private theorem lpChunk35_8_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 28 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_8_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 30 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_8_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 32 = (-14:ℤ) := by decide +kernel
private theorem lpChunk35_8_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 34 = (-12:ℤ) := by decide +kernel
private theorem lpChunk35_8_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 36 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_8_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 38 = (-9:ℤ) := by decide +kernel
private theorem lpChunk35_8_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 40 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_8_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 42 = (-9:ℤ) := by decide +kernel
private theorem lpChunk35_8_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 44 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_8_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 46 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_8_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 48 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_8_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 50 = (-9:ℤ) := by decide +kernel
private theorem lpChunk35_8_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 52 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_8_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 54 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_8_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 56 = (-16:ℤ) := by decide +kernel
private theorem lpChunk35_8_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 58 = (-5:ℤ) := by decide +kernel
private theorem lpChunk35_8_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 60 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_8_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_8_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 62 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_8_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 63 = (0:ℤ) := by decide +kernel
private theorem lpAll35_8 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_8 j.val = lpChunkClaim35_8[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_8_0
  · exact lpChunk35_8_1
  · exact lpChunk35_8_2
  · exact lpChunk35_8_3
  · exact lpChunk35_8_4
  · exact lpChunk35_8_5
  · exact lpChunk35_8_6
  · exact lpChunk35_8_7
  · exact lpChunk35_8_8
  · exact lpChunk35_8_9
  · exact lpChunk35_8_10
  · exact lpChunk35_8_11
  · exact lpChunk35_8_12
  · exact lpChunk35_8_13
  · exact lpChunk35_8_14
  · exact lpChunk35_8_15
  · exact lpChunk35_8_16
  · exact lpChunk35_8_17
  · exact lpChunk35_8_18
  · exact lpChunk35_8_19
  · exact lpChunk35_8_20
  · exact lpChunk35_8_21
  · exact lpChunk35_8_22
  · exact lpChunk35_8_23
  · exact lpChunk35_8_24
  · exact lpChunk35_8_25
  · exact lpChunk35_8_26
  · exact lpChunk35_8_27
  · exact lpChunk35_8_28
  · exact lpChunk35_8_29
  · exact lpChunk35_8_30
  · exact lpChunk35_8_31
  · exact lpChunk35_8_32
  · exact lpChunk35_8_33
  · exact lpChunk35_8_34
  · exact lpChunk35_8_35
  · exact lpChunk35_8_36
  · exact lpChunk35_8_37
  · exact lpChunk35_8_38
  · exact lpChunk35_8_39
  · exact lpChunk35_8_40
  · exact lpChunk35_8_41
  · exact lpChunk35_8_42
  · exact lpChunk35_8_43
  · exact lpChunk35_8_44
  · exact lpChunk35_8_45
  · exact lpChunk35_8_46
  · exact lpChunk35_8_47
  · exact lpChunk35_8_48
  · exact lpChunk35_8_49
  · exact lpChunk35_8_50
  · exact lpChunk35_8_51
  · exact lpChunk35_8_52
  · exact lpChunk35_8_53
  · exact lpChunk35_8_54
  · exact lpChunk35_8_55
  · exact lpChunk35_8_56
  · exact lpChunk35_8_57
  · exact lpChunk35_8_58
  · exact lpChunk35_8_59
  · exact lpChunk35_8_60
  · exact lpChunk35_8_61
  · exact lpChunk35_8_62
  · exact lpChunk35_8_63
def lpNode35_8 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_8 := .leaf lpCombo35_8
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_8 lpCombo35_8 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_8[j]!)
    (by decide +kernel) lpAll35_8 (by decide +kernel))

#print axioms lpNode35_8

end UnionClosedBoundary.FiniteMask
