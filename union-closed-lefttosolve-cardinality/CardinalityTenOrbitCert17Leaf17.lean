import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitCert17Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim17_17 : List ℤ := [0, -6, 0, 0, 0, -1, 0, 0, 0, -11, 0, 0, 0, -3, 0, 0, 0, -13, 0, 0, 0, -6, 0, 0, -1, -20, 0, 0, 0, -6, 0, 0, -3, -51, 0, 0, 0, -29, 0, 0, -11, -53, 0, 0, -5, -32, 0, 0, -13, -53, 0, 0, -4, -30, 0, 0, -18, -36, 0, 0, -4, -14, -1, -30]
private theorem lpChunk17_17_0 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_1 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 1 = (-6:ℤ) := by decide +kernel
private theorem lpChunk17_17_2 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_3 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_4 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_5 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 5 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_17_6 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_7 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_8 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_9 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 9 = (-11:ℤ) := by decide +kernel
private theorem lpChunk17_17_10 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_11 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_12 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_13 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 13 = (-3:ℤ) := by decide +kernel
private theorem lpChunk17_17_14 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_15 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_16 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_17 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 17 = (-13:ℤ) := by decide +kernel
private theorem lpChunk17_17_18 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_19 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_20 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_21 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 21 = (-6:ℤ) := by decide +kernel
private theorem lpChunk17_17_22 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_23 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_24 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 24 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_17_25 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 25 = (-20:ℤ) := by decide +kernel
private theorem lpChunk17_17_26 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_27 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_28 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_29 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 29 = (-6:ℤ) := by decide +kernel
private theorem lpChunk17_17_30 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_31 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_32 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 32 = (-3:ℤ) := by decide +kernel
private theorem lpChunk17_17_33 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 33 = (-51:ℤ) := by decide +kernel
private theorem lpChunk17_17_34 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_35 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_36 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_37 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 37 = (-29:ℤ) := by decide +kernel
private theorem lpChunk17_17_38 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_39 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_40 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 40 = (-11:ℤ) := by decide +kernel
private theorem lpChunk17_17_41 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 41 = (-53:ℤ) := by decide +kernel
private theorem lpChunk17_17_42 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_43 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_44 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 44 = (-5:ℤ) := by decide +kernel
private theorem lpChunk17_17_45 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 45 = (-32:ℤ) := by decide +kernel
private theorem lpChunk17_17_46 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_47 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_48 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 48 = (-13:ℤ) := by decide +kernel
private theorem lpChunk17_17_49 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 49 = (-53:ℤ) := by decide +kernel
private theorem lpChunk17_17_50 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_51 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_52 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 52 = (-4:ℤ) := by decide +kernel
private theorem lpChunk17_17_53 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 53 = (-30:ℤ) := by decide +kernel
private theorem lpChunk17_17_54 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_55 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_56 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 56 = (-18:ℤ) := by decide +kernel
private theorem lpChunk17_17_57 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 57 = (-36:ℤ) := by decide +kernel
private theorem lpChunk17_17_58 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_59 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_17_60 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 60 = (-4:ℤ) := by decide +kernel
private theorem lpChunk17_17_61 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 61 = (-14:ℤ) := by decide +kernel
private theorem lpChunk17_17_62 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 62 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_17_63 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 63 = (-30:ℤ) := by decide +kernel
private theorem lpAll17_17 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_17 j.val = lpChunkClaim17_17[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk17_17_0
  · exact lpChunk17_17_1
  · exact lpChunk17_17_2
  · exact lpChunk17_17_3
  · exact lpChunk17_17_4
  · exact lpChunk17_17_5
  · exact lpChunk17_17_6
  · exact lpChunk17_17_7
  · exact lpChunk17_17_8
  · exact lpChunk17_17_9
  · exact lpChunk17_17_10
  · exact lpChunk17_17_11
  · exact lpChunk17_17_12
  · exact lpChunk17_17_13
  · exact lpChunk17_17_14
  · exact lpChunk17_17_15
  · exact lpChunk17_17_16
  · exact lpChunk17_17_17
  · exact lpChunk17_17_18
  · exact lpChunk17_17_19
  · exact lpChunk17_17_20
  · exact lpChunk17_17_21
  · exact lpChunk17_17_22
  · exact lpChunk17_17_23
  · exact lpChunk17_17_24
  · exact lpChunk17_17_25
  · exact lpChunk17_17_26
  · exact lpChunk17_17_27
  · exact lpChunk17_17_28
  · exact lpChunk17_17_29
  · exact lpChunk17_17_30
  · exact lpChunk17_17_31
  · exact lpChunk17_17_32
  · exact lpChunk17_17_33
  · exact lpChunk17_17_34
  · exact lpChunk17_17_35
  · exact lpChunk17_17_36
  · exact lpChunk17_17_37
  · exact lpChunk17_17_38
  · exact lpChunk17_17_39
  · exact lpChunk17_17_40
  · exact lpChunk17_17_41
  · exact lpChunk17_17_42
  · exact lpChunk17_17_43
  · exact lpChunk17_17_44
  · exact lpChunk17_17_45
  · exact lpChunk17_17_46
  · exact lpChunk17_17_47
  · exact lpChunk17_17_48
  · exact lpChunk17_17_49
  · exact lpChunk17_17_50
  · exact lpChunk17_17_51
  · exact lpChunk17_17_52
  · exact lpChunk17_17_53
  · exact lpChunk17_17_54
  · exact lpChunk17_17_55
  · exact lpChunk17_17_56
  · exact lpChunk17_17_57
  · exact lpChunk17_17_58
  · exact lpChunk17_17_59
  · exact lpChunk17_17_60
  · exact lpChunk17_17_61
  · exact lpChunk17_17_62
  · exact lpChunk17_17_63
def lpNode17_17 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_17 := .leaf lpCombo17_17
  (lpPass_from_cached_chunks tenOrbitShape17 (shapeKnown 10 tenOrbitShape17) lpAssume17_17 lpCombo17_17 tenOrbitSlotMask17 tenOrbitSlotMask17_checked (fun j => lpChunkClaim17_17[j]!)
    (by decide +kernel) lpAll17_17 (by decide +kernel))

#print axioms lpNode17_17

end UnionClosedBoundary.FiniteMask
