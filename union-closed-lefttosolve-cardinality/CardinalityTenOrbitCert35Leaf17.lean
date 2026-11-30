import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_17 : List ℤ := [-4, 0, -12, 0, -12, 0, -17, 0, -8, 0, -14, 0, -12, 0, -15, 0, -15, 0, -23, 0, -24, 0, -18, 0, -24, 0, -18, 0, -22, 0, -12, 0, -17, 0, -23, 0, -24, 0, -18, 0, -24, 0, -18, 0, -21, 0, -13, 0, -33, 0, -34, 0, -38, 0, -26, 0, -37, 0, -18, 0, -30, 0, -12, -15]
private theorem lpChunk35_17_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 0 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_17_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 2 = (-12:ℤ) := by decide +kernel
private theorem lpChunk35_17_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 4 = (-12:ℤ) := by decide +kernel
private theorem lpChunk35_17_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 6 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_17_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 8 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_17_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 10 = (-14:ℤ) := by decide +kernel
private theorem lpChunk35_17_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 12 = (-12:ℤ) := by decide +kernel
private theorem lpChunk35_17_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 14 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_17_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 16 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_17_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 18 = (-23:ℤ) := by decide +kernel
private theorem lpChunk35_17_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 20 = (-24:ℤ) := by decide +kernel
private theorem lpChunk35_17_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 22 = (-18:ℤ) := by decide +kernel
private theorem lpChunk35_17_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 24 = (-24:ℤ) := by decide +kernel
private theorem lpChunk35_17_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 26 = (-18:ℤ) := by decide +kernel
private theorem lpChunk35_17_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 28 = (-22:ℤ) := by decide +kernel
private theorem lpChunk35_17_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 30 = (-12:ℤ) := by decide +kernel
private theorem lpChunk35_17_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 32 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_17_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 34 = (-23:ℤ) := by decide +kernel
private theorem lpChunk35_17_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 36 = (-24:ℤ) := by decide +kernel
private theorem lpChunk35_17_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 38 = (-18:ℤ) := by decide +kernel
private theorem lpChunk35_17_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 40 = (-24:ℤ) := by decide +kernel
private theorem lpChunk35_17_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 42 = (-18:ℤ) := by decide +kernel
private theorem lpChunk35_17_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 44 = (-21:ℤ) := by decide +kernel
private theorem lpChunk35_17_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 46 = (-13:ℤ) := by decide +kernel
private theorem lpChunk35_17_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 48 = (-33:ℤ) := by decide +kernel
private theorem lpChunk35_17_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 50 = (-34:ℤ) := by decide +kernel
private theorem lpChunk35_17_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 52 = (-38:ℤ) := by decide +kernel
private theorem lpChunk35_17_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 54 = (-26:ℤ) := by decide +kernel
private theorem lpChunk35_17_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 56 = (-37:ℤ) := by decide +kernel
private theorem lpChunk35_17_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 58 = (-18:ℤ) := by decide +kernel
private theorem lpChunk35_17_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 60 = (-30:ℤ) := by decide +kernel
private theorem lpChunk35_17_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_17_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 62 = (-12:ℤ) := by decide +kernel
private theorem lpChunk35_17_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 63 = (-15:ℤ) := by decide +kernel
private theorem lpAll35_17 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_17 j.val = lpChunkClaim35_17[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_17_0
  · exact lpChunk35_17_1
  · exact lpChunk35_17_2
  · exact lpChunk35_17_3
  · exact lpChunk35_17_4
  · exact lpChunk35_17_5
  · exact lpChunk35_17_6
  · exact lpChunk35_17_7
  · exact lpChunk35_17_8
  · exact lpChunk35_17_9
  · exact lpChunk35_17_10
  · exact lpChunk35_17_11
  · exact lpChunk35_17_12
  · exact lpChunk35_17_13
  · exact lpChunk35_17_14
  · exact lpChunk35_17_15
  · exact lpChunk35_17_16
  · exact lpChunk35_17_17
  · exact lpChunk35_17_18
  · exact lpChunk35_17_19
  · exact lpChunk35_17_20
  · exact lpChunk35_17_21
  · exact lpChunk35_17_22
  · exact lpChunk35_17_23
  · exact lpChunk35_17_24
  · exact lpChunk35_17_25
  · exact lpChunk35_17_26
  · exact lpChunk35_17_27
  · exact lpChunk35_17_28
  · exact lpChunk35_17_29
  · exact lpChunk35_17_30
  · exact lpChunk35_17_31
  · exact lpChunk35_17_32
  · exact lpChunk35_17_33
  · exact lpChunk35_17_34
  · exact lpChunk35_17_35
  · exact lpChunk35_17_36
  · exact lpChunk35_17_37
  · exact lpChunk35_17_38
  · exact lpChunk35_17_39
  · exact lpChunk35_17_40
  · exact lpChunk35_17_41
  · exact lpChunk35_17_42
  · exact lpChunk35_17_43
  · exact lpChunk35_17_44
  · exact lpChunk35_17_45
  · exact lpChunk35_17_46
  · exact lpChunk35_17_47
  · exact lpChunk35_17_48
  · exact lpChunk35_17_49
  · exact lpChunk35_17_50
  · exact lpChunk35_17_51
  · exact lpChunk35_17_52
  · exact lpChunk35_17_53
  · exact lpChunk35_17_54
  · exact lpChunk35_17_55
  · exact lpChunk35_17_56
  · exact lpChunk35_17_57
  · exact lpChunk35_17_58
  · exact lpChunk35_17_59
  · exact lpChunk35_17_60
  · exact lpChunk35_17_61
  · exact lpChunk35_17_62
  · exact lpChunk35_17_63
def lpNode35_17 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_17 := .leaf lpCombo35_17
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_17 lpCombo35_17 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_17[j]!)
    (by decide +kernel) lpAll35_17 (by decide +kernel))

#print axioms lpNode35_17

end UnionClosedBoundary.FiniteMask
