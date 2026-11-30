import CardinalityTenOrbitCert8Data
import CardinalityTenOrbitCert8Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim8_6 : List ℤ := [-20, -22, -22, -11, 0, 0, 0, 0, -20, -7, -7, 0, 0, 0, 0, 0, -20, -7, -7, 0, 0, 0, 0, 0, -28, -3, -3, 0, 0, 0, 0, 0, -78, -69, -69, -29, 0, 0, 0, 0, -57, -19, -28, -4, 0, 0, 0, 0, -47, -19, -19, -4, 0, 0, 0, 0, -38, -9, -10, 0, -14, 0, 0, 0]
private theorem lpChunk8_6_0 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 0 = (-20:ℤ) := by decide +kernel
private theorem lpChunk8_6_1 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 1 = (-22:ℤ) := by decide +kernel
private theorem lpChunk8_6_2 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 2 = (-22:ℤ) := by decide +kernel
private theorem lpChunk8_6_3 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 3 = (-11:ℤ) := by decide +kernel
private theorem lpChunk8_6_4 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_5 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_6 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_7 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_8 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 8 = (-20:ℤ) := by decide +kernel
private theorem lpChunk8_6_9 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 9 = (-7:ℤ) := by decide +kernel
private theorem lpChunk8_6_10 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 10 = (-7:ℤ) := by decide +kernel
private theorem lpChunk8_6_11 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_12 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_13 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_14 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_15 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_16 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 16 = (-20:ℤ) := by decide +kernel
private theorem lpChunk8_6_17 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 17 = (-7:ℤ) := by decide +kernel
private theorem lpChunk8_6_18 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 18 = (-7:ℤ) := by decide +kernel
private theorem lpChunk8_6_19 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_20 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_21 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_22 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_23 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_24 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 24 = (-28:ℤ) := by decide +kernel
private theorem lpChunk8_6_25 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 25 = (-3:ℤ) := by decide +kernel
private theorem lpChunk8_6_26 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 26 = (-3:ℤ) := by decide +kernel
private theorem lpChunk8_6_27 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_28 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_29 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_30 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_31 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_32 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 32 = (-78:ℤ) := by decide +kernel
private theorem lpChunk8_6_33 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 33 = (-69:ℤ) := by decide +kernel
private theorem lpChunk8_6_34 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 34 = (-69:ℤ) := by decide +kernel
private theorem lpChunk8_6_35 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 35 = (-29:ℤ) := by decide +kernel
private theorem lpChunk8_6_36 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_37 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_38 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_39 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_40 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 40 = (-57:ℤ) := by decide +kernel
private theorem lpChunk8_6_41 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 41 = (-19:ℤ) := by decide +kernel
private theorem lpChunk8_6_42 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 42 = (-28:ℤ) := by decide +kernel
private theorem lpChunk8_6_43 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 43 = (-4:ℤ) := by decide +kernel
private theorem lpChunk8_6_44 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_45 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_46 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_47 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_48 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 48 = (-47:ℤ) := by decide +kernel
private theorem lpChunk8_6_49 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 49 = (-19:ℤ) := by decide +kernel
private theorem lpChunk8_6_50 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 50 = (-19:ℤ) := by decide +kernel
private theorem lpChunk8_6_51 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 51 = (-4:ℤ) := by decide +kernel
private theorem lpChunk8_6_52 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_53 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_54 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_55 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_56 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 56 = (-38:ℤ) := by decide +kernel
private theorem lpChunk8_6_57 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 57 = (-9:ℤ) := by decide +kernel
private theorem lpChunk8_6_58 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 58 = (-10:ℤ) := by decide +kernel
private theorem lpChunk8_6_59 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_60 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 60 = (-14:ℤ) := by decide +kernel
private theorem lpChunk8_6_61 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_62 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk8_6_63 : lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 63 = (0:ℤ) := by decide +kernel
private theorem lpAll8_6 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask8 lpCombo8_6 j.val = lpChunkClaim8_6[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk8_6_0
  · exact lpChunk8_6_1
  · exact lpChunk8_6_2
  · exact lpChunk8_6_3
  · exact lpChunk8_6_4
  · exact lpChunk8_6_5
  · exact lpChunk8_6_6
  · exact lpChunk8_6_7
  · exact lpChunk8_6_8
  · exact lpChunk8_6_9
  · exact lpChunk8_6_10
  · exact lpChunk8_6_11
  · exact lpChunk8_6_12
  · exact lpChunk8_6_13
  · exact lpChunk8_6_14
  · exact lpChunk8_6_15
  · exact lpChunk8_6_16
  · exact lpChunk8_6_17
  · exact lpChunk8_6_18
  · exact lpChunk8_6_19
  · exact lpChunk8_6_20
  · exact lpChunk8_6_21
  · exact lpChunk8_6_22
  · exact lpChunk8_6_23
  · exact lpChunk8_6_24
  · exact lpChunk8_6_25
  · exact lpChunk8_6_26
  · exact lpChunk8_6_27
  · exact lpChunk8_6_28
  · exact lpChunk8_6_29
  · exact lpChunk8_6_30
  · exact lpChunk8_6_31
  · exact lpChunk8_6_32
  · exact lpChunk8_6_33
  · exact lpChunk8_6_34
  · exact lpChunk8_6_35
  · exact lpChunk8_6_36
  · exact lpChunk8_6_37
  · exact lpChunk8_6_38
  · exact lpChunk8_6_39
  · exact lpChunk8_6_40
  · exact lpChunk8_6_41
  · exact lpChunk8_6_42
  · exact lpChunk8_6_43
  · exact lpChunk8_6_44
  · exact lpChunk8_6_45
  · exact lpChunk8_6_46
  · exact lpChunk8_6_47
  · exact lpChunk8_6_48
  · exact lpChunk8_6_49
  · exact lpChunk8_6_50
  · exact lpChunk8_6_51
  · exact lpChunk8_6_52
  · exact lpChunk8_6_53
  · exact lpChunk8_6_54
  · exact lpChunk8_6_55
  · exact lpChunk8_6_56
  · exact lpChunk8_6_57
  · exact lpChunk8_6_58
  · exact lpChunk8_6_59
  · exact lpChunk8_6_60
  · exact lpChunk8_6_61
  · exact lpChunk8_6_62
  · exact lpChunk8_6_63
def lpNode8_6 : ShapeUnsat 10 tenOrbitShape8 lpAssume8_6 := .leaf lpCombo8_6
  (lpPass_from_cached_chunks tenOrbitShape8 (shapeKnown 10 tenOrbitShape8) lpAssume8_6 lpCombo8_6 tenOrbitSlotMask8 tenOrbitSlotMask8_checked (fun j => lpChunkClaim8_6[j]!)
    (by decide +kernel) lpAll8_6 (by decide +kernel))

#print axioms lpNode8_6

end UnionClosedBoundary.FiniteMask
