import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_9 : List ℤ := [-10, 0, -10, 0, -10, 0, -6, 0, -27, 0, -19, 0, -19, 0, -6, 0, -28, 0, -19, 0, -19, 0, -6, 0, -39, 0, -17, 0, -17, 0, -3, 0, -26, 0, -19, 0, -19, 0, -6, 0, -39, 0, -17, 0, -17, 0, -3, 0, -39, 0, -17, 0, -17, 0, -3, 0, -48, 0, -17, 0, -19, 0, -3, -3]
private theorem lpChunk35_9_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 0 = (-10:ℤ) := by decide +kernel
private theorem lpChunk35_9_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 2 = (-10:ℤ) := by decide +kernel
private theorem lpChunk35_9_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 4 = (-10:ℤ) := by decide +kernel
private theorem lpChunk35_9_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 6 = (-6:ℤ) := by decide +kernel
private theorem lpChunk35_9_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 8 = (-27:ℤ) := by decide +kernel
private theorem lpChunk35_9_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 10 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_9_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 12 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_9_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 14 = (-6:ℤ) := by decide +kernel
private theorem lpChunk35_9_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 16 = (-28:ℤ) := by decide +kernel
private theorem lpChunk35_9_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 18 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_9_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 20 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_9_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 22 = (-6:ℤ) := by decide +kernel
private theorem lpChunk35_9_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 24 = (-39:ℤ) := by decide +kernel
private theorem lpChunk35_9_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 26 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_9_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 28 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_9_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 30 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_9_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 32 = (-26:ℤ) := by decide +kernel
private theorem lpChunk35_9_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 34 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_9_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 36 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_9_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 38 = (-6:ℤ) := by decide +kernel
private theorem lpChunk35_9_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 40 = (-39:ℤ) := by decide +kernel
private theorem lpChunk35_9_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 42 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_9_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 44 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_9_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 46 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_9_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 48 = (-39:ℤ) := by decide +kernel
private theorem lpChunk35_9_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 50 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_9_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 52 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_9_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 54 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_9_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 56 = (-48:ℤ) := by decide +kernel
private theorem lpChunk35_9_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 58 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_9_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 60 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_9_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_9_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 62 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_9_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 63 = (-3:ℤ) := by decide +kernel
private theorem lpAll35_9 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_9 j.val = lpChunkClaim35_9[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_9_0
  · exact lpChunk35_9_1
  · exact lpChunk35_9_2
  · exact lpChunk35_9_3
  · exact lpChunk35_9_4
  · exact lpChunk35_9_5
  · exact lpChunk35_9_6
  · exact lpChunk35_9_7
  · exact lpChunk35_9_8
  · exact lpChunk35_9_9
  · exact lpChunk35_9_10
  · exact lpChunk35_9_11
  · exact lpChunk35_9_12
  · exact lpChunk35_9_13
  · exact lpChunk35_9_14
  · exact lpChunk35_9_15
  · exact lpChunk35_9_16
  · exact lpChunk35_9_17
  · exact lpChunk35_9_18
  · exact lpChunk35_9_19
  · exact lpChunk35_9_20
  · exact lpChunk35_9_21
  · exact lpChunk35_9_22
  · exact lpChunk35_9_23
  · exact lpChunk35_9_24
  · exact lpChunk35_9_25
  · exact lpChunk35_9_26
  · exact lpChunk35_9_27
  · exact lpChunk35_9_28
  · exact lpChunk35_9_29
  · exact lpChunk35_9_30
  · exact lpChunk35_9_31
  · exact lpChunk35_9_32
  · exact lpChunk35_9_33
  · exact lpChunk35_9_34
  · exact lpChunk35_9_35
  · exact lpChunk35_9_36
  · exact lpChunk35_9_37
  · exact lpChunk35_9_38
  · exact lpChunk35_9_39
  · exact lpChunk35_9_40
  · exact lpChunk35_9_41
  · exact lpChunk35_9_42
  · exact lpChunk35_9_43
  · exact lpChunk35_9_44
  · exact lpChunk35_9_45
  · exact lpChunk35_9_46
  · exact lpChunk35_9_47
  · exact lpChunk35_9_48
  · exact lpChunk35_9_49
  · exact lpChunk35_9_50
  · exact lpChunk35_9_51
  · exact lpChunk35_9_52
  · exact lpChunk35_9_53
  · exact lpChunk35_9_54
  · exact lpChunk35_9_55
  · exact lpChunk35_9_56
  · exact lpChunk35_9_57
  · exact lpChunk35_9_58
  · exact lpChunk35_9_59
  · exact lpChunk35_9_60
  · exact lpChunk35_9_61
  · exact lpChunk35_9_62
  · exact lpChunk35_9_63
def lpNode35_9 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_9 := .leaf lpCombo35_9
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_9 lpCombo35_9 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_9[j]!)
    (by decide +kernel) lpAll35_9 (by decide +kernel))

#print axioms lpNode35_9

end UnionClosedBoundary.FiniteMask
