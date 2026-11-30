import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitCert17Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim17_24 : List ℤ := [-9, -24, 0, 0, -8, -18, 0, 0, -1, -7, 0, 0, 0, 0, 0, 0, -27, -44, 0, 0, -18, -20, 0, 0, -6, -9, 0, 0, 0, 0, 0, 0, -26, -43, 0, 0, -16, -22, 0, 0, -6, -8, 0, 0, 0, 0, 0, 0, -40, -55, 0, 0, -20, -20, 0, 0, -9, -9, 0, 0, 0, 0, 0, 0]
private theorem lpChunk17_24_0 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 0 = (-9:ℤ) := by decide +kernel
private theorem lpChunk17_24_1 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 1 = (-24:ℤ) := by decide +kernel
private theorem lpChunk17_24_2 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_3 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_4 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 4 = (-8:ℤ) := by decide +kernel
private theorem lpChunk17_24_5 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 5 = (-18:ℤ) := by decide +kernel
private theorem lpChunk17_24_6 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_7 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_8 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 8 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_24_9 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 9 = (-7:ℤ) := by decide +kernel
private theorem lpChunk17_24_10 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_11 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_12 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_13 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_14 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_15 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_16 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 16 = (-27:ℤ) := by decide +kernel
private theorem lpChunk17_24_17 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 17 = (-44:ℤ) := by decide +kernel
private theorem lpChunk17_24_18 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_19 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_20 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 20 = (-18:ℤ) := by decide +kernel
private theorem lpChunk17_24_21 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 21 = (-20:ℤ) := by decide +kernel
private theorem lpChunk17_24_22 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_23 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_24 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 24 = (-6:ℤ) := by decide +kernel
private theorem lpChunk17_24_25 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 25 = (-9:ℤ) := by decide +kernel
private theorem lpChunk17_24_26 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_27 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_28 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_29 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_30 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_31 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_32 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 32 = (-26:ℤ) := by decide +kernel
private theorem lpChunk17_24_33 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 33 = (-43:ℤ) := by decide +kernel
private theorem lpChunk17_24_34 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_35 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_36 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 36 = (-16:ℤ) := by decide +kernel
private theorem lpChunk17_24_37 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 37 = (-22:ℤ) := by decide +kernel
private theorem lpChunk17_24_38 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_39 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_40 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 40 = (-6:ℤ) := by decide +kernel
private theorem lpChunk17_24_41 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 41 = (-8:ℤ) := by decide +kernel
private theorem lpChunk17_24_42 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_43 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_44 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_45 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_46 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_47 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_48 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 48 = (-40:ℤ) := by decide +kernel
private theorem lpChunk17_24_49 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 49 = (-55:ℤ) := by decide +kernel
private theorem lpChunk17_24_50 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_51 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_52 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 52 = (-20:ℤ) := by decide +kernel
private theorem lpChunk17_24_53 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 53 = (-20:ℤ) := by decide +kernel
private theorem lpChunk17_24_54 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_55 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_56 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 56 = (-9:ℤ) := by decide +kernel
private theorem lpChunk17_24_57 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 57 = (-9:ℤ) := by decide +kernel
private theorem lpChunk17_24_58 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_59 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_60 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_61 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_62 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_24_63 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 63 = (0:ℤ) := by decide +kernel
private theorem lpAll17_24 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_24 j.val = lpChunkClaim17_24[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk17_24_0
  · exact lpChunk17_24_1
  · exact lpChunk17_24_2
  · exact lpChunk17_24_3
  · exact lpChunk17_24_4
  · exact lpChunk17_24_5
  · exact lpChunk17_24_6
  · exact lpChunk17_24_7
  · exact lpChunk17_24_8
  · exact lpChunk17_24_9
  · exact lpChunk17_24_10
  · exact lpChunk17_24_11
  · exact lpChunk17_24_12
  · exact lpChunk17_24_13
  · exact lpChunk17_24_14
  · exact lpChunk17_24_15
  · exact lpChunk17_24_16
  · exact lpChunk17_24_17
  · exact lpChunk17_24_18
  · exact lpChunk17_24_19
  · exact lpChunk17_24_20
  · exact lpChunk17_24_21
  · exact lpChunk17_24_22
  · exact lpChunk17_24_23
  · exact lpChunk17_24_24
  · exact lpChunk17_24_25
  · exact lpChunk17_24_26
  · exact lpChunk17_24_27
  · exact lpChunk17_24_28
  · exact lpChunk17_24_29
  · exact lpChunk17_24_30
  · exact lpChunk17_24_31
  · exact lpChunk17_24_32
  · exact lpChunk17_24_33
  · exact lpChunk17_24_34
  · exact lpChunk17_24_35
  · exact lpChunk17_24_36
  · exact lpChunk17_24_37
  · exact lpChunk17_24_38
  · exact lpChunk17_24_39
  · exact lpChunk17_24_40
  · exact lpChunk17_24_41
  · exact lpChunk17_24_42
  · exact lpChunk17_24_43
  · exact lpChunk17_24_44
  · exact lpChunk17_24_45
  · exact lpChunk17_24_46
  · exact lpChunk17_24_47
  · exact lpChunk17_24_48
  · exact lpChunk17_24_49
  · exact lpChunk17_24_50
  · exact lpChunk17_24_51
  · exact lpChunk17_24_52
  · exact lpChunk17_24_53
  · exact lpChunk17_24_54
  · exact lpChunk17_24_55
  · exact lpChunk17_24_56
  · exact lpChunk17_24_57
  · exact lpChunk17_24_58
  · exact lpChunk17_24_59
  · exact lpChunk17_24_60
  · exact lpChunk17_24_61
  · exact lpChunk17_24_62
  · exact lpChunk17_24_63
def lpNode17_24 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_24 := .leaf lpCombo17_24
  (lpPass_from_cached_chunks tenOrbitShape17 (shapeKnown 10 tenOrbitShape17) lpAssume17_24 lpCombo17_24 tenOrbitSlotMask17 tenOrbitSlotMask17_checked (fun j => lpChunkClaim17_24[j]!)
    (by decide +kernel) lpAll17_24 (by decide +kernel))

#print axioms lpNode17_24

end UnionClosedBoundary.FiniteMask
