import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitCert17Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim17_6 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 0, 0, 0, -19, 0, 0, 0, -5, 0, 0, 0, -19, 0, 0, -5, -45, 0, 0, -18, -41, 0, 0, 0, -5, 0, 0, 0, -20, 0, 0, -6, -45, 0, 0, -20, -41, 0, 0, -6, -45, 0, 0, -20, -41, 0, 0, -45, -85, 0, 0, -47, -34, -47, -78]
private theorem lpChunk17_6_0 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_1 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_2 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_3 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_4 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_5 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_6 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_7 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_8 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_9 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 9 = (-5:ℤ) := by decide +kernel
private theorem lpChunk17_6_10 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_11 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_12 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_13 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 13 = (-19:ℤ) := by decide +kernel
private theorem lpChunk17_6_14 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_15 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_16 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_17 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 17 = (-5:ℤ) := by decide +kernel
private theorem lpChunk17_6_18 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_19 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_20 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_21 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 21 = (-19:ℤ) := by decide +kernel
private theorem lpChunk17_6_22 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_23 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_24 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 24 = (-5:ℤ) := by decide +kernel
private theorem lpChunk17_6_25 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 25 = (-45:ℤ) := by decide +kernel
private theorem lpChunk17_6_26 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_27 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_28 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 28 = (-18:ℤ) := by decide +kernel
private theorem lpChunk17_6_29 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 29 = (-41:ℤ) := by decide +kernel
private theorem lpChunk17_6_30 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_31 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_32 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_33 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 33 = (-5:ℤ) := by decide +kernel
private theorem lpChunk17_6_34 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_35 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_36 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_37 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 37 = (-20:ℤ) := by decide +kernel
private theorem lpChunk17_6_38 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_39 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_40 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 40 = (-6:ℤ) := by decide +kernel
private theorem lpChunk17_6_41 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 41 = (-45:ℤ) := by decide +kernel
private theorem lpChunk17_6_42 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_43 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_44 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 44 = (-20:ℤ) := by decide +kernel
private theorem lpChunk17_6_45 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 45 = (-41:ℤ) := by decide +kernel
private theorem lpChunk17_6_46 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_47 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_48 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 48 = (-6:ℤ) := by decide +kernel
private theorem lpChunk17_6_49 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 49 = (-45:ℤ) := by decide +kernel
private theorem lpChunk17_6_50 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_51 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_52 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 52 = (-20:ℤ) := by decide +kernel
private theorem lpChunk17_6_53 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 53 = (-41:ℤ) := by decide +kernel
private theorem lpChunk17_6_54 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_55 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_56 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 56 = (-45:ℤ) := by decide +kernel
private theorem lpChunk17_6_57 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 57 = (-85:ℤ) := by decide +kernel
private theorem lpChunk17_6_58 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_59 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk17_6_60 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 60 = (-47:ℤ) := by decide +kernel
private theorem lpChunk17_6_61 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 61 = (-34:ℤ) := by decide +kernel
private theorem lpChunk17_6_62 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 62 = (-47:ℤ) := by decide +kernel
private theorem lpChunk17_6_63 : lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 63 = (-78:ℤ) := by decide +kernel
private theorem lpAll17_6 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask17 lpCombo17_6 j.val = lpChunkClaim17_6[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk17_6_0
  · exact lpChunk17_6_1
  · exact lpChunk17_6_2
  · exact lpChunk17_6_3
  · exact lpChunk17_6_4
  · exact lpChunk17_6_5
  · exact lpChunk17_6_6
  · exact lpChunk17_6_7
  · exact lpChunk17_6_8
  · exact lpChunk17_6_9
  · exact lpChunk17_6_10
  · exact lpChunk17_6_11
  · exact lpChunk17_6_12
  · exact lpChunk17_6_13
  · exact lpChunk17_6_14
  · exact lpChunk17_6_15
  · exact lpChunk17_6_16
  · exact lpChunk17_6_17
  · exact lpChunk17_6_18
  · exact lpChunk17_6_19
  · exact lpChunk17_6_20
  · exact lpChunk17_6_21
  · exact lpChunk17_6_22
  · exact lpChunk17_6_23
  · exact lpChunk17_6_24
  · exact lpChunk17_6_25
  · exact lpChunk17_6_26
  · exact lpChunk17_6_27
  · exact lpChunk17_6_28
  · exact lpChunk17_6_29
  · exact lpChunk17_6_30
  · exact lpChunk17_6_31
  · exact lpChunk17_6_32
  · exact lpChunk17_6_33
  · exact lpChunk17_6_34
  · exact lpChunk17_6_35
  · exact lpChunk17_6_36
  · exact lpChunk17_6_37
  · exact lpChunk17_6_38
  · exact lpChunk17_6_39
  · exact lpChunk17_6_40
  · exact lpChunk17_6_41
  · exact lpChunk17_6_42
  · exact lpChunk17_6_43
  · exact lpChunk17_6_44
  · exact lpChunk17_6_45
  · exact lpChunk17_6_46
  · exact lpChunk17_6_47
  · exact lpChunk17_6_48
  · exact lpChunk17_6_49
  · exact lpChunk17_6_50
  · exact lpChunk17_6_51
  · exact lpChunk17_6_52
  · exact lpChunk17_6_53
  · exact lpChunk17_6_54
  · exact lpChunk17_6_55
  · exact lpChunk17_6_56
  · exact lpChunk17_6_57
  · exact lpChunk17_6_58
  · exact lpChunk17_6_59
  · exact lpChunk17_6_60
  · exact lpChunk17_6_61
  · exact lpChunk17_6_62
  · exact lpChunk17_6_63
def lpNode17_6 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_6 := .leaf lpCombo17_6
  (lpPass_from_cached_chunks tenOrbitShape17 (shapeKnown 10 tenOrbitShape17) lpAssume17_6 lpCombo17_6 tenOrbitSlotMask17 tenOrbitSlotMask17_checked (fun j => lpChunkClaim17_6[j]!)
    (by decide +kernel) lpAll17_6 (by decide +kernel))

#print axioms lpNode17_6

end UnionClosedBoundary.FiniteMask
