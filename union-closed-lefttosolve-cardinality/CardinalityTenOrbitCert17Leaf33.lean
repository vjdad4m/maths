import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitCert17Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim17_33 : List ℤ := [0, -5, 0, 0, 0, -4, 0, 0, 0, -26, 0, 0, 0, -22, 0, 0, -1, -25, 0, 0, 0, -23, 0, 0, -7, -53, 0, 0, -3, -52, 0, 0, 0, -12, 0, 0, 0, -10, 0, 0, -2, -32, 0, 0, -1, -25, 0, 0, -3, -41, 0, 0, -1, -39, 0, 0, -10, -60, 0, 0, -5, -54, -2, -47]
private theorem lpChunk17_33_0 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_1 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 1 = (-5:ℤ) := by decide +kernel
private theorem lpChunk17_33_2 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_3 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_4 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_5 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 5 = (-4:ℤ) := by decide +kernel
private theorem lpChunk17_33_6 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_7 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_8 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_9 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 9 = (-26:ℤ) := by decide +kernel
private theorem lpChunk17_33_10 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_11 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_12 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_13 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 13 = (-22:ℤ) := by decide +kernel
private theorem lpChunk17_33_14 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_15 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_16 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 16 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_33_17 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 17 = (-25:ℤ) := by decide +kernel
private theorem lpChunk17_33_18 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_19 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_20 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_21 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 21 = (-23:ℤ) := by decide +kernel
private theorem lpChunk17_33_22 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_23 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_24 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 24 = (-7:ℤ) := by decide +kernel
private theorem lpChunk17_33_25 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 25 = (-53:ℤ) := by decide +kernel
private theorem lpChunk17_33_26 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_27 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_28 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 28 = (-3:ℤ) := by decide +kernel
private theorem lpChunk17_33_29 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 29 = (-52:ℤ) := by decide +kernel
private theorem lpChunk17_33_30 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_31 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_32 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_33 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 33 = (-12:ℤ) := by decide +kernel
private theorem lpChunk17_33_34 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_35 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_36 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_37 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 37 = (-10:ℤ) := by decide +kernel
private theorem lpChunk17_33_38 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_39 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_40 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 40 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_33_41 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 41 = (-32:ℤ) := by decide +kernel
private theorem lpChunk17_33_42 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_43 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_44 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 44 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_33_45 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 45 = (-25:ℤ) := by decide +kernel
private theorem lpChunk17_33_46 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_47 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_48 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 48 = (-3:ℤ) := by decide +kernel
private theorem lpChunk17_33_49 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 49 = (-41:ℤ) := by decide +kernel
private theorem lpChunk17_33_50 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_51 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_52 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 52 = (-1:ℤ) := by decide +kernel
private theorem lpChunk17_33_53 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 53 = (-39:ℤ) := by decide +kernel
private theorem lpChunk17_33_54 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_55 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_56 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 56 = (-10:ℤ) := by decide +kernel
private theorem lpChunk17_33_57 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 57 = (-60:ℤ) := by decide +kernel
private theorem lpChunk17_33_58 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_59 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_33_60 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 60 = (-5:ℤ) := by decide +kernel
private theorem lpChunk17_33_61 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 61 = (-54:ℤ) := by decide +kernel
private theorem lpChunk17_33_62 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 62 = (-2:ℤ) := by decide +kernel
private theorem lpChunk17_33_63 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 63 = (-47:ℤ) := by decide +kernel
private theorem lpAll17_33 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_33 j.val = lpChunkClaim17_33[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk17_33_0
  · exact lpChunk17_33_1
  · exact lpChunk17_33_2
  · exact lpChunk17_33_3
  · exact lpChunk17_33_4
  · exact lpChunk17_33_5
  · exact lpChunk17_33_6
  · exact lpChunk17_33_7
  · exact lpChunk17_33_8
  · exact lpChunk17_33_9
  · exact lpChunk17_33_10
  · exact lpChunk17_33_11
  · exact lpChunk17_33_12
  · exact lpChunk17_33_13
  · exact lpChunk17_33_14
  · exact lpChunk17_33_15
  · exact lpChunk17_33_16
  · exact lpChunk17_33_17
  · exact lpChunk17_33_18
  · exact lpChunk17_33_19
  · exact lpChunk17_33_20
  · exact lpChunk17_33_21
  · exact lpChunk17_33_22
  · exact lpChunk17_33_23
  · exact lpChunk17_33_24
  · exact lpChunk17_33_25
  · exact lpChunk17_33_26
  · exact lpChunk17_33_27
  · exact lpChunk17_33_28
  · exact lpChunk17_33_29
  · exact lpChunk17_33_30
  · exact lpChunk17_33_31
  · exact lpChunk17_33_32
  · exact lpChunk17_33_33
  · exact lpChunk17_33_34
  · exact lpChunk17_33_35
  · exact lpChunk17_33_36
  · exact lpChunk17_33_37
  · exact lpChunk17_33_38
  · exact lpChunk17_33_39
  · exact lpChunk17_33_40
  · exact lpChunk17_33_41
  · exact lpChunk17_33_42
  · exact lpChunk17_33_43
  · exact lpChunk17_33_44
  · exact lpChunk17_33_45
  · exact lpChunk17_33_46
  · exact lpChunk17_33_47
  · exact lpChunk17_33_48
  · exact lpChunk17_33_49
  · exact lpChunk17_33_50
  · exact lpChunk17_33_51
  · exact lpChunk17_33_52
  · exact lpChunk17_33_53
  · exact lpChunk17_33_54
  · exact lpChunk17_33_55
  · exact lpChunk17_33_56
  · exact lpChunk17_33_57
  · exact lpChunk17_33_58
  · exact lpChunk17_33_59
  · exact lpChunk17_33_60
  · exact lpChunk17_33_61
  · exact lpChunk17_33_62
  · exact lpChunk17_33_63
def lpNode17_33 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_33 := .leaf lpCombo17_33
  (lpPass_from_cached_chunks tenOrbitShape17 (shapeKnown 10 tenOrbitShape17) lpAssume17_33 lpCombo17_33 tenOrbitSlotMask17 tenOrbitSlotMask17_checked (fun j => lpChunkClaim17_33[j]!)
    (by decide +kernel) lpAll17_33 (by decide +kernel))

#print axioms lpNode17_33

end UnionClosedBoundary.FiniteMask
