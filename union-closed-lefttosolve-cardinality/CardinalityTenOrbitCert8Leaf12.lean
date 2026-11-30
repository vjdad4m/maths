import CardinalityTenOrbitCert8Data
import CardinalityTenOrbitCert8Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim8_12 : List ℤ := [-2, -2, 0, -2, 0, 0, 0, 0, -16, -15, -15, -8, 0, 0, 0, 0, -15, -15, -15, -8, 0, 0, 0, 0, -32, -28, -28, -14, 0, 0, 0, 0, -15, -15, -15, -8, 0, 0, 0, 0, -32, -28, -28, -14, 0, 0, 0, 0, -39, -24, -25, -9, 0, 0, 0, 0, -48, -34, -30, -12, -43, -15, -15, -11]
private theorem lpChunk8_12_0 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 0 = (-2:ℤ) := by decide +kernel
private theorem lpChunk8_12_1 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 1 = (-2:ℤ) := by decide +kernel
private theorem lpChunk8_12_2 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_3 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 3 = (-2:ℤ) := by decide +kernel
private theorem lpChunk8_12_4 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_5 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_6 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_7 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_8 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 8 = (-16:ℤ) := by decide +kernel
private theorem lpChunk8_12_9 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 9 = (-15:ℤ) := by decide +kernel
private theorem lpChunk8_12_10 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 10 = (-15:ℤ) := by decide +kernel
private theorem lpChunk8_12_11 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 11 = (-8:ℤ) := by decide +kernel
private theorem lpChunk8_12_12 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_13 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_14 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_15 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_16 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 16 = (-15:ℤ) := by decide +kernel
private theorem lpChunk8_12_17 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 17 = (-15:ℤ) := by decide +kernel
private theorem lpChunk8_12_18 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 18 = (-15:ℤ) := by decide +kernel
private theorem lpChunk8_12_19 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 19 = (-8:ℤ) := by decide +kernel
private theorem lpChunk8_12_20 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_21 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_22 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_23 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_24 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 24 = (-32:ℤ) := by decide +kernel
private theorem lpChunk8_12_25 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 25 = (-28:ℤ) := by decide +kernel
private theorem lpChunk8_12_26 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 26 = (-28:ℤ) := by decide +kernel
private theorem lpChunk8_12_27 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 27 = (-14:ℤ) := by decide +kernel
private theorem lpChunk8_12_28 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_29 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_30 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_31 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_32 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 32 = (-15:ℤ) := by decide +kernel
private theorem lpChunk8_12_33 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 33 = (-15:ℤ) := by decide +kernel
private theorem lpChunk8_12_34 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 34 = (-15:ℤ) := by decide +kernel
private theorem lpChunk8_12_35 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 35 = (-8:ℤ) := by decide +kernel
private theorem lpChunk8_12_36 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_37 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_38 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_39 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_40 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 40 = (-32:ℤ) := by decide +kernel
private theorem lpChunk8_12_41 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 41 = (-28:ℤ) := by decide +kernel
private theorem lpChunk8_12_42 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 42 = (-28:ℤ) := by decide +kernel
private theorem lpChunk8_12_43 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 43 = (-14:ℤ) := by decide +kernel
private theorem lpChunk8_12_44 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_45 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_46 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_47 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_48 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 48 = (-39:ℤ) := by decide +kernel
private theorem lpChunk8_12_49 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 49 = (-24:ℤ) := by decide +kernel
private theorem lpChunk8_12_50 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 50 = (-25:ℤ) := by decide +kernel
private theorem lpChunk8_12_51 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 51 = (-9:ℤ) := by decide +kernel
private theorem lpChunk8_12_52 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_53 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_54 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_55 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_12_56 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 56 = (-48:ℤ) := by decide +kernel
private theorem lpChunk8_12_57 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 57 = (-34:ℤ) := by decide +kernel
private theorem lpChunk8_12_58 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 58 = (-30:ℤ) := by decide +kernel
private theorem lpChunk8_12_59 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 59 = (-12:ℤ) := by decide +kernel
private theorem lpChunk8_12_60 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 60 = (-43:ℤ) := by decide +kernel
private theorem lpChunk8_12_61 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 61 = (-15:ℤ) := by decide +kernel
private theorem lpChunk8_12_62 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 62 = (-15:ℤ) := by decide +kernel
private theorem lpChunk8_12_63 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 63 = (-11:ℤ) := by decide +kernel
private theorem lpAll8_12 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_12 j.val = lpChunkClaim8_12[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk8_12_0
  · exact lpChunk8_12_1
  · exact lpChunk8_12_2
  · exact lpChunk8_12_3
  · exact lpChunk8_12_4
  · exact lpChunk8_12_5
  · exact lpChunk8_12_6
  · exact lpChunk8_12_7
  · exact lpChunk8_12_8
  · exact lpChunk8_12_9
  · exact lpChunk8_12_10
  · exact lpChunk8_12_11
  · exact lpChunk8_12_12
  · exact lpChunk8_12_13
  · exact lpChunk8_12_14
  · exact lpChunk8_12_15
  · exact lpChunk8_12_16
  · exact lpChunk8_12_17
  · exact lpChunk8_12_18
  · exact lpChunk8_12_19
  · exact lpChunk8_12_20
  · exact lpChunk8_12_21
  · exact lpChunk8_12_22
  · exact lpChunk8_12_23
  · exact lpChunk8_12_24
  · exact lpChunk8_12_25
  · exact lpChunk8_12_26
  · exact lpChunk8_12_27
  · exact lpChunk8_12_28
  · exact lpChunk8_12_29
  · exact lpChunk8_12_30
  · exact lpChunk8_12_31
  · exact lpChunk8_12_32
  · exact lpChunk8_12_33
  · exact lpChunk8_12_34
  · exact lpChunk8_12_35
  · exact lpChunk8_12_36
  · exact lpChunk8_12_37
  · exact lpChunk8_12_38
  · exact lpChunk8_12_39
  · exact lpChunk8_12_40
  · exact lpChunk8_12_41
  · exact lpChunk8_12_42
  · exact lpChunk8_12_43
  · exact lpChunk8_12_44
  · exact lpChunk8_12_45
  · exact lpChunk8_12_46
  · exact lpChunk8_12_47
  · exact lpChunk8_12_48
  · exact lpChunk8_12_49
  · exact lpChunk8_12_50
  · exact lpChunk8_12_51
  · exact lpChunk8_12_52
  · exact lpChunk8_12_53
  · exact lpChunk8_12_54
  · exact lpChunk8_12_55
  · exact lpChunk8_12_56
  · exact lpChunk8_12_57
  · exact lpChunk8_12_58
  · exact lpChunk8_12_59
  · exact lpChunk8_12_60
  · exact lpChunk8_12_61
  · exact lpChunk8_12_62
  · exact lpChunk8_12_63
def lpNode8_12 : ShapeUnsat 10 tenOrbitShape8 lpAssume8_12 := .leaf lpCombo8_12
  (lpPass_from_cached_chunks tenOrbitShape8 (shapeKnown 10 tenOrbitShape8) lpAssume8_12 lpCombo8_12 tenOrbitSlotMask8 tenOrbitSlotMask8_checked (fun j => lpChunkClaim8_12[j]!)
    (by decide +kernel) lpAll8_12 (by decide +kernel))

#print axioms lpNode8_12

end UnionClosedBoundary.FiniteMask
