import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitCert17Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim17_13 : List ℤ := [-4, -29, 0, 0, -3, -32, 0, 0, -22, -62, 0, 0, -23, -48, 0, 0, -4, -27, 0, 0, -2, -18, 0, 0, -18, -41, 0, 0, -13, -7, 0, 0, -5, -28, 0, 0, -5, -17, 0, 0, -18, -41, 0, 0, -8, -16, 0, 0, -4, -16, 0, 0, -2, -11, 0, 0, -11, -24, 0, 0, -3, -10, 0, -6]
private theorem lpChunk17_13_0 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 0 = (-4:ℤ) := by decide +kernel
private theorem lpChunk17_13_1 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 1 = (-29:ℤ) := by decide +kernel
private theorem lpChunk17_13_2 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_3 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_4 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 4 = (-3:ℤ) := by decide +kernel
private theorem lpChunk17_13_5 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 5 = (-32:ℤ) := by decide +kernel
private theorem lpChunk17_13_6 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_7 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_8 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 8 = (-22:ℤ) := by decide +kernel
private theorem lpChunk17_13_9 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 9 = (-62:ℤ) := by decide +kernel
private theorem lpChunk17_13_10 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_11 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_12 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 12 = (-23:ℤ) := by decide +kernel
private theorem lpChunk17_13_13 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 13 = (-48:ℤ) := by decide +kernel
private theorem lpChunk17_13_14 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_15 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_16 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 16 = (-4:ℤ) := by decide +kernel
private theorem lpChunk17_13_17 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 17 = (-27:ℤ) := by decide +kernel
private theorem lpChunk17_13_18 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_19 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_20 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 20 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_13_21 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 21 = (-18:ℤ) := by decide +kernel
private theorem lpChunk17_13_22 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_23 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_24 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 24 = (-18:ℤ) := by decide +kernel
private theorem lpChunk17_13_25 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 25 = (-41:ℤ) := by decide +kernel
private theorem lpChunk17_13_26 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_27 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_28 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 28 = (-13:ℤ) := by decide +kernel
private theorem lpChunk17_13_29 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 29 = (-7:ℤ) := by decide +kernel
private theorem lpChunk17_13_30 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_31 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_32 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 32 = (-5:ℤ) := by decide +kernel
private theorem lpChunk17_13_33 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 33 = (-28:ℤ) := by decide +kernel
private theorem lpChunk17_13_34 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_35 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_36 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 36 = (-5:ℤ) := by decide +kernel
private theorem lpChunk17_13_37 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 37 = (-17:ℤ) := by decide +kernel
private theorem lpChunk17_13_38 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_39 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_40 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 40 = (-18:ℤ) := by decide +kernel
private theorem lpChunk17_13_41 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 41 = (-41:ℤ) := by decide +kernel
private theorem lpChunk17_13_42 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_43 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_44 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 44 = (-8:ℤ) := by decide +kernel
private theorem lpChunk17_13_45 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 45 = (-16:ℤ) := by decide +kernel
private theorem lpChunk17_13_46 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_47 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_48 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 48 = (-4:ℤ) := by decide +kernel
private theorem lpChunk17_13_49 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 49 = (-16:ℤ) := by decide +kernel
private theorem lpChunk17_13_50 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_51 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_52 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 52 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_13_53 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 53 = (-11:ℤ) := by decide +kernel
private theorem lpChunk17_13_54 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_55 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_56 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 56 = (-11:ℤ) := by decide +kernel
private theorem lpChunk17_13_57 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 57 = (-24:ℤ) := by decide +kernel
private theorem lpChunk17_13_58 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_59 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_60 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 60 = (-3:ℤ) := by decide +kernel
private theorem lpChunk17_13_61 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 61 = (-10:ℤ) := by decide +kernel
private theorem lpChunk17_13_62 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_13_63 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 63 = (-6:ℤ) := by decide +kernel
private theorem lpAll17_13 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_13 j.val = lpChunkClaim17_13[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk17_13_0
  · exact lpChunk17_13_1
  · exact lpChunk17_13_2
  · exact lpChunk17_13_3
  · exact lpChunk17_13_4
  · exact lpChunk17_13_5
  · exact lpChunk17_13_6
  · exact lpChunk17_13_7
  · exact lpChunk17_13_8
  · exact lpChunk17_13_9
  · exact lpChunk17_13_10
  · exact lpChunk17_13_11
  · exact lpChunk17_13_12
  · exact lpChunk17_13_13
  · exact lpChunk17_13_14
  · exact lpChunk17_13_15
  · exact lpChunk17_13_16
  · exact lpChunk17_13_17
  · exact lpChunk17_13_18
  · exact lpChunk17_13_19
  · exact lpChunk17_13_20
  · exact lpChunk17_13_21
  · exact lpChunk17_13_22
  · exact lpChunk17_13_23
  · exact lpChunk17_13_24
  · exact lpChunk17_13_25
  · exact lpChunk17_13_26
  · exact lpChunk17_13_27
  · exact lpChunk17_13_28
  · exact lpChunk17_13_29
  · exact lpChunk17_13_30
  · exact lpChunk17_13_31
  · exact lpChunk17_13_32
  · exact lpChunk17_13_33
  · exact lpChunk17_13_34
  · exact lpChunk17_13_35
  · exact lpChunk17_13_36
  · exact lpChunk17_13_37
  · exact lpChunk17_13_38
  · exact lpChunk17_13_39
  · exact lpChunk17_13_40
  · exact lpChunk17_13_41
  · exact lpChunk17_13_42
  · exact lpChunk17_13_43
  · exact lpChunk17_13_44
  · exact lpChunk17_13_45
  · exact lpChunk17_13_46
  · exact lpChunk17_13_47
  · exact lpChunk17_13_48
  · exact lpChunk17_13_49
  · exact lpChunk17_13_50
  · exact lpChunk17_13_51
  · exact lpChunk17_13_52
  · exact lpChunk17_13_53
  · exact lpChunk17_13_54
  · exact lpChunk17_13_55
  · exact lpChunk17_13_56
  · exact lpChunk17_13_57
  · exact lpChunk17_13_58
  · exact lpChunk17_13_59
  · exact lpChunk17_13_60
  · exact lpChunk17_13_61
  · exact lpChunk17_13_62
  · exact lpChunk17_13_63
def lpNode17_13 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_13 := .leaf lpCombo17_13
  (lpPass_from_cached_chunks tenOrbitShape17 (shapeKnown 10 tenOrbitShape17) lpAssume17_13 lpCombo17_13 tenOrbitSlotMask17 tenOrbitSlotMask17_checked (fun j => lpChunkClaim17_13[j]!)
    (by decide +kernel) lpAll17_13 (by decide +kernel))

#print axioms lpNode17_13

end UnionClosedBoundary.FiniteMask
