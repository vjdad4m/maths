import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_28 : List ℤ := [-22, 0, -26, 0, -17, 0, -8, 0, -56, 0, -46, 0, -31, 0, -8, 0, -55, 0, -43, 0, -32, 0, -7, 0, -101, 0, -45, 0, -50, 0, -4, 0, -17, 0, -7, 0, -4, 0, 0, 0, -31, 0, -13, 0, -4, 0, 0, 0, -31, 0, -13, 0, -4, 0, 0, 0, -38, 0, -14, 0, -3, 0, 0, 0]
private theorem lpChunk35_28_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 0 = (-22:ℤ) := by decide +kernel
private theorem lpChunk35_28_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 2 = (-26:ℤ) := by decide +kernel
private theorem lpChunk35_28_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 4 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_28_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 6 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_28_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 8 = (-56:ℤ) := by decide +kernel
private theorem lpChunk35_28_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 10 = (-46:ℤ) := by decide +kernel
private theorem lpChunk35_28_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 12 = (-31:ℤ) := by decide +kernel
private theorem lpChunk35_28_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 14 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_28_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 16 = (-55:ℤ) := by decide +kernel
private theorem lpChunk35_28_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 18 = (-43:ℤ) := by decide +kernel
private theorem lpChunk35_28_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 20 = (-32:ℤ) := by decide +kernel
private theorem lpChunk35_28_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 22 = (-7:ℤ) := by decide +kernel
private theorem lpChunk35_28_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 24 = (-101:ℤ) := by decide +kernel
private theorem lpChunk35_28_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 26 = (-45:ℤ) := by decide +kernel
private theorem lpChunk35_28_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 28 = (-50:ℤ) := by decide +kernel
private theorem lpChunk35_28_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 30 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_28_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 32 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_28_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 34 = (-7:ℤ) := by decide +kernel
private theorem lpChunk35_28_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 36 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_28_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 40 = (-31:ℤ) := by decide +kernel
private theorem lpChunk35_28_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 42 = (-13:ℤ) := by decide +kernel
private theorem lpChunk35_28_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 44 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_28_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 48 = (-31:ℤ) := by decide +kernel
private theorem lpChunk35_28_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 50 = (-13:ℤ) := by decide +kernel
private theorem lpChunk35_28_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 52 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_28_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 56 = (-38:ℤ) := by decide +kernel
private theorem lpChunk35_28_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 58 = (-14:ℤ) := by decide +kernel
private theorem lpChunk35_28_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 60 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_28_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_28_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 63 = (0:ℤ) := by decide +kernel
private theorem lpAll35_28 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_28 j.val = lpChunkClaim35_28[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_28_0
  · exact lpChunk35_28_1
  · exact lpChunk35_28_2
  · exact lpChunk35_28_3
  · exact lpChunk35_28_4
  · exact lpChunk35_28_5
  · exact lpChunk35_28_6
  · exact lpChunk35_28_7
  · exact lpChunk35_28_8
  · exact lpChunk35_28_9
  · exact lpChunk35_28_10
  · exact lpChunk35_28_11
  · exact lpChunk35_28_12
  · exact lpChunk35_28_13
  · exact lpChunk35_28_14
  · exact lpChunk35_28_15
  · exact lpChunk35_28_16
  · exact lpChunk35_28_17
  · exact lpChunk35_28_18
  · exact lpChunk35_28_19
  · exact lpChunk35_28_20
  · exact lpChunk35_28_21
  · exact lpChunk35_28_22
  · exact lpChunk35_28_23
  · exact lpChunk35_28_24
  · exact lpChunk35_28_25
  · exact lpChunk35_28_26
  · exact lpChunk35_28_27
  · exact lpChunk35_28_28
  · exact lpChunk35_28_29
  · exact lpChunk35_28_30
  · exact lpChunk35_28_31
  · exact lpChunk35_28_32
  · exact lpChunk35_28_33
  · exact lpChunk35_28_34
  · exact lpChunk35_28_35
  · exact lpChunk35_28_36
  · exact lpChunk35_28_37
  · exact lpChunk35_28_38
  · exact lpChunk35_28_39
  · exact lpChunk35_28_40
  · exact lpChunk35_28_41
  · exact lpChunk35_28_42
  · exact lpChunk35_28_43
  · exact lpChunk35_28_44
  · exact lpChunk35_28_45
  · exact lpChunk35_28_46
  · exact lpChunk35_28_47
  · exact lpChunk35_28_48
  · exact lpChunk35_28_49
  · exact lpChunk35_28_50
  · exact lpChunk35_28_51
  · exact lpChunk35_28_52
  · exact lpChunk35_28_53
  · exact lpChunk35_28_54
  · exact lpChunk35_28_55
  · exact lpChunk35_28_56
  · exact lpChunk35_28_57
  · exact lpChunk35_28_58
  · exact lpChunk35_28_59
  · exact lpChunk35_28_60
  · exact lpChunk35_28_61
  · exact lpChunk35_28_62
  · exact lpChunk35_28_63
def lpNode35_28 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_28 := .leaf lpCombo35_28
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_28 lpCombo35_28 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_28[j]!)
    (by decide +kernel) lpAll35_28 (by decide +kernel))

#print axioms lpNode35_28

end UnionClosedBoundary.FiniteMask
