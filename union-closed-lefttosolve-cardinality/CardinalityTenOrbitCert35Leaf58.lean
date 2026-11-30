import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_58 : List ℤ := [-6, 0, -12, 0, -24, 0, -29, 0, -20, 0, -26, 0, -42, 0, -51, 0, -15, 0, -14, 0, -33, 0, -35, 0, -44, 0, -42, 0, -51, 0, -60, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -6, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, -7, 0, -5, -9]
private theorem lpChunk35_58_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 0 = (-6:ℤ) := by decide +kernel
private theorem lpChunk35_58_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 2 = (-12:ℤ) := by decide +kernel
private theorem lpChunk35_58_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 4 = (-24:ℤ) := by decide +kernel
private theorem lpChunk35_58_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 6 = (-29:ℤ) := by decide +kernel
private theorem lpChunk35_58_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 8 = (-20:ℤ) := by decide +kernel
private theorem lpChunk35_58_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 10 = (-26:ℤ) := by decide +kernel
private theorem lpChunk35_58_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 12 = (-42:ℤ) := by decide +kernel
private theorem lpChunk35_58_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 14 = (-51:ℤ) := by decide +kernel
private theorem lpChunk35_58_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 16 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_58_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 18 = (-14:ℤ) := by decide +kernel
private theorem lpChunk35_58_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 20 = (-33:ℤ) := by decide +kernel
private theorem lpChunk35_58_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 22 = (-35:ℤ) := by decide +kernel
private theorem lpChunk35_58_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 24 = (-44:ℤ) := by decide +kernel
private theorem lpChunk35_58_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 26 = (-42:ℤ) := by decide +kernel
private theorem lpChunk35_58_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 28 = (-51:ℤ) := by decide +kernel
private theorem lpChunk35_58_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 30 = (-60:ℤ) := by decide +kernel
private theorem lpChunk35_58_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 40 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_58_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 44 = (-6:ℤ) := by decide +kernel
private theorem lpChunk35_58_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 46 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_58_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 52 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_58_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 56 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_58_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 58 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_58_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 60 = (-7:ℤ) := by decide +kernel
private theorem lpChunk35_58_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_58_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 62 = (-5:ℤ) := by decide +kernel
private theorem lpChunk35_58_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 63 = (-9:ℤ) := by decide +kernel
private theorem lpAll35_58 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_58 j.val = lpChunkClaim35_58[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_58_0
  · exact lpChunk35_58_1
  · exact lpChunk35_58_2
  · exact lpChunk35_58_3
  · exact lpChunk35_58_4
  · exact lpChunk35_58_5
  · exact lpChunk35_58_6
  · exact lpChunk35_58_7
  · exact lpChunk35_58_8
  · exact lpChunk35_58_9
  · exact lpChunk35_58_10
  · exact lpChunk35_58_11
  · exact lpChunk35_58_12
  · exact lpChunk35_58_13
  · exact lpChunk35_58_14
  · exact lpChunk35_58_15
  · exact lpChunk35_58_16
  · exact lpChunk35_58_17
  · exact lpChunk35_58_18
  · exact lpChunk35_58_19
  · exact lpChunk35_58_20
  · exact lpChunk35_58_21
  · exact lpChunk35_58_22
  · exact lpChunk35_58_23
  · exact lpChunk35_58_24
  · exact lpChunk35_58_25
  · exact lpChunk35_58_26
  · exact lpChunk35_58_27
  · exact lpChunk35_58_28
  · exact lpChunk35_58_29
  · exact lpChunk35_58_30
  · exact lpChunk35_58_31
  · exact lpChunk35_58_32
  · exact lpChunk35_58_33
  · exact lpChunk35_58_34
  · exact lpChunk35_58_35
  · exact lpChunk35_58_36
  · exact lpChunk35_58_37
  · exact lpChunk35_58_38
  · exact lpChunk35_58_39
  · exact lpChunk35_58_40
  · exact lpChunk35_58_41
  · exact lpChunk35_58_42
  · exact lpChunk35_58_43
  · exact lpChunk35_58_44
  · exact lpChunk35_58_45
  · exact lpChunk35_58_46
  · exact lpChunk35_58_47
  · exact lpChunk35_58_48
  · exact lpChunk35_58_49
  · exact lpChunk35_58_50
  · exact lpChunk35_58_51
  · exact lpChunk35_58_52
  · exact lpChunk35_58_53
  · exact lpChunk35_58_54
  · exact lpChunk35_58_55
  · exact lpChunk35_58_56
  · exact lpChunk35_58_57
  · exact lpChunk35_58_58
  · exact lpChunk35_58_59
  · exact lpChunk35_58_60
  · exact lpChunk35_58_61
  · exact lpChunk35_58_62
  · exact lpChunk35_58_63
def lpNode35_58 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_58 := .leaf lpCombo35_58
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_58 lpCombo35_58 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_58[j]!)
    (by decide +kernel) lpAll35_58 (by decide +kernel))

#print axioms lpNode35_58

end UnionClosedBoundary.FiniteMask
