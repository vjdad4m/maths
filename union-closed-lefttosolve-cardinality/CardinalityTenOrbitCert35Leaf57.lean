import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_57 : List ℤ := [-16, 0, -27, 0, -19, 0, -16, 0, -42, 0, -56, 0, -38, 0, -30, 0, -8, 0, -4, 0, -3, 0, -1, 0, -25, 0, -12, 0, -11, 0, -1, 0, -33, 0, -35, 0, -25, 0, -17, 0, -59, 0, -57, 0, -33, 0, -34, 0, -10, 0, -7, 0, -3, 0, -1, 0, -26, 0, -10, 0, -9, 0, 0, 0]
private theorem lpChunk35_57_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 0 = (-16:ℤ) := by decide +kernel
private theorem lpChunk35_57_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 2 = (-27:ℤ) := by decide +kernel
private theorem lpChunk35_57_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 4 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_57_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 6 = (-16:ℤ) := by decide +kernel
private theorem lpChunk35_57_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 8 = (-42:ℤ) := by decide +kernel
private theorem lpChunk35_57_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 10 = (-56:ℤ) := by decide +kernel
private theorem lpChunk35_57_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 12 = (-38:ℤ) := by decide +kernel
private theorem lpChunk35_57_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 14 = (-30:ℤ) := by decide +kernel
private theorem lpChunk35_57_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 16 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_57_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 18 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_57_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 20 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_57_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 22 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_57_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 24 = (-25:ℤ) := by decide +kernel
private theorem lpChunk35_57_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 26 = (-12:ℤ) := by decide +kernel
private theorem lpChunk35_57_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 28 = (-11:ℤ) := by decide +kernel
private theorem lpChunk35_57_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 30 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_57_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 32 = (-33:ℤ) := by decide +kernel
private theorem lpChunk35_57_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 34 = (-35:ℤ) := by decide +kernel
private theorem lpChunk35_57_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 36 = (-25:ℤ) := by decide +kernel
private theorem lpChunk35_57_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 38 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_57_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 40 = (-59:ℤ) := by decide +kernel
private theorem lpChunk35_57_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 42 = (-57:ℤ) := by decide +kernel
private theorem lpChunk35_57_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 44 = (-33:ℤ) := by decide +kernel
private theorem lpChunk35_57_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 46 = (-34:ℤ) := by decide +kernel
private theorem lpChunk35_57_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 48 = (-10:ℤ) := by decide +kernel
private theorem lpChunk35_57_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 50 = (-7:ℤ) := by decide +kernel
private theorem lpChunk35_57_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 52 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_57_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 54 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_57_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 56 = (-26:ℤ) := by decide +kernel
private theorem lpChunk35_57_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 58 = (-10:ℤ) := by decide +kernel
private theorem lpChunk35_57_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 60 = (-9:ℤ) := by decide +kernel
private theorem lpChunk35_57_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_57_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 63 = (0:ℤ) := by decide +kernel
private theorem lpAll35_57 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_57 j.val = lpChunkClaim35_57[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_57_0
  · exact lpChunk35_57_1
  · exact lpChunk35_57_2
  · exact lpChunk35_57_3
  · exact lpChunk35_57_4
  · exact lpChunk35_57_5
  · exact lpChunk35_57_6
  · exact lpChunk35_57_7
  · exact lpChunk35_57_8
  · exact lpChunk35_57_9
  · exact lpChunk35_57_10
  · exact lpChunk35_57_11
  · exact lpChunk35_57_12
  · exact lpChunk35_57_13
  · exact lpChunk35_57_14
  · exact lpChunk35_57_15
  · exact lpChunk35_57_16
  · exact lpChunk35_57_17
  · exact lpChunk35_57_18
  · exact lpChunk35_57_19
  · exact lpChunk35_57_20
  · exact lpChunk35_57_21
  · exact lpChunk35_57_22
  · exact lpChunk35_57_23
  · exact lpChunk35_57_24
  · exact lpChunk35_57_25
  · exact lpChunk35_57_26
  · exact lpChunk35_57_27
  · exact lpChunk35_57_28
  · exact lpChunk35_57_29
  · exact lpChunk35_57_30
  · exact lpChunk35_57_31
  · exact lpChunk35_57_32
  · exact lpChunk35_57_33
  · exact lpChunk35_57_34
  · exact lpChunk35_57_35
  · exact lpChunk35_57_36
  · exact lpChunk35_57_37
  · exact lpChunk35_57_38
  · exact lpChunk35_57_39
  · exact lpChunk35_57_40
  · exact lpChunk35_57_41
  · exact lpChunk35_57_42
  · exact lpChunk35_57_43
  · exact lpChunk35_57_44
  · exact lpChunk35_57_45
  · exact lpChunk35_57_46
  · exact lpChunk35_57_47
  · exact lpChunk35_57_48
  · exact lpChunk35_57_49
  · exact lpChunk35_57_50
  · exact lpChunk35_57_51
  · exact lpChunk35_57_52
  · exact lpChunk35_57_53
  · exact lpChunk35_57_54
  · exact lpChunk35_57_55
  · exact lpChunk35_57_56
  · exact lpChunk35_57_57
  · exact lpChunk35_57_58
  · exact lpChunk35_57_59
  · exact lpChunk35_57_60
  · exact lpChunk35_57_61
  · exact lpChunk35_57_62
  · exact lpChunk35_57_63
def lpNode35_57 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_57 := .leaf lpCombo35_57
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_57 lpCombo35_57 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_57[j]!)
    (by decide +kernel) lpAll35_57 (by decide +kernel))

#print axioms lpNode35_57

end UnionClosedBoundary.FiniteMask
