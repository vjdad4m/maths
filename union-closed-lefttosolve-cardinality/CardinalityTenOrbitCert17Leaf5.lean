import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitCert17Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim17_5 : List ℤ := [0, -4, 0, 0, -2, -19, 0, 0, -2, -20, 0, 0, -2, -43, 0, 0, -2, -19, 0, 0, -9, -45, 0, 0, -9, -35, 0, 0, 0, 0, 0, 0, -3, -19, 0, 0, -8, -35, 0, 0, -9, -44, 0, 0, 0, 0, 0, 0, -9, -43, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -32, -23, -131]
private theorem lpChunk17_5_0 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_1 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 1 = (-4:ℤ) := by decide +kernel
private theorem lpChunk17_5_2 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_3 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_4 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 4 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_5_5 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 5 = (-19:ℤ) := by decide +kernel
private theorem lpChunk17_5_6 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_7 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_8 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 8 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_5_9 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 9 = (-20:ℤ) := by decide +kernel
private theorem lpChunk17_5_10 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_11 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_12 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 12 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_5_13 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 13 = (-43:ℤ) := by decide +kernel
private theorem lpChunk17_5_14 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_15 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_16 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 16 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_5_17 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 17 = (-19:ℤ) := by decide +kernel
private theorem lpChunk17_5_18 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_19 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_20 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 20 = (-9:ℤ) := by decide +kernel
private theorem lpChunk17_5_21 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 21 = (-45:ℤ) := by decide +kernel
private theorem lpChunk17_5_22 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_23 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_24 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 24 = (-9:ℤ) := by decide +kernel
private theorem lpChunk17_5_25 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 25 = (-35:ℤ) := by decide +kernel
private theorem lpChunk17_5_26 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_27 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_28 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_29 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_30 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_31 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_32 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 32 = (-3:ℤ) := by decide +kernel
private theorem lpChunk17_5_33 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 33 = (-19:ℤ) := by decide +kernel
private theorem lpChunk17_5_34 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_35 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_36 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 36 = (-8:ℤ) := by decide +kernel
private theorem lpChunk17_5_37 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 37 = (-35:ℤ) := by decide +kernel
private theorem lpChunk17_5_38 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_39 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_40 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 40 = (-9:ℤ) := by decide +kernel
private theorem lpChunk17_5_41 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 41 = (-44:ℤ) := by decide +kernel
private theorem lpChunk17_5_42 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_43 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_44 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_45 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_46 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_47 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_48 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 48 = (-9:ℤ) := by decide +kernel
private theorem lpChunk17_5_49 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 49 = (-43:ℤ) := by decide +kernel
private theorem lpChunk17_5_50 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_51 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_52 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_53 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_54 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_55 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_56 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_57 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_58 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_59 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_60 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_5_61 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 61 = (-32:ℤ) := by decide +kernel
private theorem lpChunk17_5_62 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 62 = (-23:ℤ) := by decide +kernel
private theorem lpChunk17_5_63 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 63 = (-131:ℤ) := by decide +kernel
private theorem lpAll17_5 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_5 j.val = lpChunkClaim17_5[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk17_5_0
  · exact lpChunk17_5_1
  · exact lpChunk17_5_2
  · exact lpChunk17_5_3
  · exact lpChunk17_5_4
  · exact lpChunk17_5_5
  · exact lpChunk17_5_6
  · exact lpChunk17_5_7
  · exact lpChunk17_5_8
  · exact lpChunk17_5_9
  · exact lpChunk17_5_10
  · exact lpChunk17_5_11
  · exact lpChunk17_5_12
  · exact lpChunk17_5_13
  · exact lpChunk17_5_14
  · exact lpChunk17_5_15
  · exact lpChunk17_5_16
  · exact lpChunk17_5_17
  · exact lpChunk17_5_18
  · exact lpChunk17_5_19
  · exact lpChunk17_5_20
  · exact lpChunk17_5_21
  · exact lpChunk17_5_22
  · exact lpChunk17_5_23
  · exact lpChunk17_5_24
  · exact lpChunk17_5_25
  · exact lpChunk17_5_26
  · exact lpChunk17_5_27
  · exact lpChunk17_5_28
  · exact lpChunk17_5_29
  · exact lpChunk17_5_30
  · exact lpChunk17_5_31
  · exact lpChunk17_5_32
  · exact lpChunk17_5_33
  · exact lpChunk17_5_34
  · exact lpChunk17_5_35
  · exact lpChunk17_5_36
  · exact lpChunk17_5_37
  · exact lpChunk17_5_38
  · exact lpChunk17_5_39
  · exact lpChunk17_5_40
  · exact lpChunk17_5_41
  · exact lpChunk17_5_42
  · exact lpChunk17_5_43
  · exact lpChunk17_5_44
  · exact lpChunk17_5_45
  · exact lpChunk17_5_46
  · exact lpChunk17_5_47
  · exact lpChunk17_5_48
  · exact lpChunk17_5_49
  · exact lpChunk17_5_50
  · exact lpChunk17_5_51
  · exact lpChunk17_5_52
  · exact lpChunk17_5_53
  · exact lpChunk17_5_54
  · exact lpChunk17_5_55
  · exact lpChunk17_5_56
  · exact lpChunk17_5_57
  · exact lpChunk17_5_58
  · exact lpChunk17_5_59
  · exact lpChunk17_5_60
  · exact lpChunk17_5_61
  · exact lpChunk17_5_62
  · exact lpChunk17_5_63
def lpNode17_5 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_5 := .leaf lpCombo17_5
  (lpPass_from_cached_chunks tenOrbitShape17 (shapeKnown 10 tenOrbitShape17) lpAssume17_5 lpCombo17_5 tenOrbitSlotMask17 tenOrbitSlotMask17_checked (fun j => lpChunkClaim17_5[j]!)
    (by decide +kernel) lpAll17_5 (by decide +kernel))

#print axioms lpNode17_5

end UnionClosedBoundary.FiniteMask
