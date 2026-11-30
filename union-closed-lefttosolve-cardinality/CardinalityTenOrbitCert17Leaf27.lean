import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitCert17Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim17_27 : List ℤ := [-1, -13, 0, 0, 0, -6, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -7, -28, 0, 0, -2, -6, 0, 0, -1, -3, 0, 0, 0, 0, 0, 0, -40, -88, 0, 0, -27, -45, 0, 0, -19, -45, 0, 0, -3, -10, 0, 0, -76, -93, 0, 0, -33, -44, 0, 0, -27, -40, 0, 0, -1, -4, 0, 0]
private theorem lpChunk17_27_0 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_27_1 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 1 = (-13:ℤ) := by decide +kernel
private theorem lpChunk17_27_2 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_3 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_4 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_5 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 5 = (-6:ℤ) := by decide +kernel
private theorem lpChunk17_27_6 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_7 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_8 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_9 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 9 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_27_10 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_11 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_12 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_13 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_14 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_15 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_16 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 16 = (-7:ℤ) := by decide +kernel
private theorem lpChunk17_27_17 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 17 = (-28:ℤ) := by decide +kernel
private theorem lpChunk17_27_18 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_19 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_20 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 20 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_27_21 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 21 = (-6:ℤ) := by decide +kernel
private theorem lpChunk17_27_22 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_23 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_24 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 24 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_27_25 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 25 = (-3:ℤ) := by decide +kernel
private theorem lpChunk17_27_26 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_27 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_28 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_29 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_30 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_31 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_32 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 32 = (-40:ℤ) := by decide +kernel
private theorem lpChunk17_27_33 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 33 = (-88:ℤ) := by decide +kernel
private theorem lpChunk17_27_34 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_35 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_36 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 36 = (-27:ℤ) := by decide +kernel
private theorem lpChunk17_27_37 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 37 = (-45:ℤ) := by decide +kernel
private theorem lpChunk17_27_38 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_39 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_40 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 40 = (-19:ℤ) := by decide +kernel
private theorem lpChunk17_27_41 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 41 = (-45:ℤ) := by decide +kernel
private theorem lpChunk17_27_42 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_43 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_44 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 44 = (-3:ℤ) := by decide +kernel
private theorem lpChunk17_27_45 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 45 = (-10:ℤ) := by decide +kernel
private theorem lpChunk17_27_46 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_47 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_48 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 48 = (-76:ℤ) := by decide +kernel
private theorem lpChunk17_27_49 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 49 = (-93:ℤ) := by decide +kernel
private theorem lpChunk17_27_50 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_51 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_52 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 52 = (-33:ℤ) := by decide +kernel
private theorem lpChunk17_27_53 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 53 = (-44:ℤ) := by decide +kernel
private theorem lpChunk17_27_54 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_55 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_56 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 56 = (-27:ℤ) := by decide +kernel
private theorem lpChunk17_27_57 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 57 = (-40:ℤ) := by decide +kernel
private theorem lpChunk17_27_58 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_59 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_60 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 60 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_27_61 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 61 = (-4:ℤ) := by decide +kernel
private theorem lpChunk17_27_62 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_27_63 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 63 = (0:ℤ) := by decide +kernel
private theorem lpAll17_27 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_27 j.val = lpChunkClaim17_27[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk17_27_0
  · exact lpChunk17_27_1
  · exact lpChunk17_27_2
  · exact lpChunk17_27_3
  · exact lpChunk17_27_4
  · exact lpChunk17_27_5
  · exact lpChunk17_27_6
  · exact lpChunk17_27_7
  · exact lpChunk17_27_8
  · exact lpChunk17_27_9
  · exact lpChunk17_27_10
  · exact lpChunk17_27_11
  · exact lpChunk17_27_12
  · exact lpChunk17_27_13
  · exact lpChunk17_27_14
  · exact lpChunk17_27_15
  · exact lpChunk17_27_16
  · exact lpChunk17_27_17
  · exact lpChunk17_27_18
  · exact lpChunk17_27_19
  · exact lpChunk17_27_20
  · exact lpChunk17_27_21
  · exact lpChunk17_27_22
  · exact lpChunk17_27_23
  · exact lpChunk17_27_24
  · exact lpChunk17_27_25
  · exact lpChunk17_27_26
  · exact lpChunk17_27_27
  · exact lpChunk17_27_28
  · exact lpChunk17_27_29
  · exact lpChunk17_27_30
  · exact lpChunk17_27_31
  · exact lpChunk17_27_32
  · exact lpChunk17_27_33
  · exact lpChunk17_27_34
  · exact lpChunk17_27_35
  · exact lpChunk17_27_36
  · exact lpChunk17_27_37
  · exact lpChunk17_27_38
  · exact lpChunk17_27_39
  · exact lpChunk17_27_40
  · exact lpChunk17_27_41
  · exact lpChunk17_27_42
  · exact lpChunk17_27_43
  · exact lpChunk17_27_44
  · exact lpChunk17_27_45
  · exact lpChunk17_27_46
  · exact lpChunk17_27_47
  · exact lpChunk17_27_48
  · exact lpChunk17_27_49
  · exact lpChunk17_27_50
  · exact lpChunk17_27_51
  · exact lpChunk17_27_52
  · exact lpChunk17_27_53
  · exact lpChunk17_27_54
  · exact lpChunk17_27_55
  · exact lpChunk17_27_56
  · exact lpChunk17_27_57
  · exact lpChunk17_27_58
  · exact lpChunk17_27_59
  · exact lpChunk17_27_60
  · exact lpChunk17_27_61
  · exact lpChunk17_27_62
  · exact lpChunk17_27_63
def lpNode17_27 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_27 := .leaf lpCombo17_27
  (lpPass_from_cached_chunks tenOrbitShape17 (shapeKnown 10 tenOrbitShape17) lpAssume17_27 lpCombo17_27 tenOrbitSlotMask17 tenOrbitSlotMask17_checked (fun j => lpChunkClaim17_27[j]!)
    (by decide +kernel) lpAll17_27 (by decide +kernel))

#print axioms lpNode17_27

end UnionClosedBoundary.FiniteMask
