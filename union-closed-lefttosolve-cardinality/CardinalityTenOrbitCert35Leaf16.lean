import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_16 : List ℤ := [-2, 0, -7, 0, -9, 0, -9, 0, -7, 0, -9, 0, -8, 0, -5, 0, -14, 0, -18, 0, -18, 0, -3, 0, -18, 0, -8, 0, -4, 0, 0, 0, -15, 0, -18, 0, -18, 0, -3, 0, -18, 0, -5, 0, -3, 0, 0, 0, -27, 0, -19, 0, -19, 0, -1, 0, -18, 0, 0, 0, -1, 0, -8, -6]
private theorem lpChunk35_16_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 0 = (-2:ℤ) := by decide +kernel
private theorem lpChunk35_16_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 2 = (-7:ℤ) := by decide +kernel
private theorem lpChunk35_16_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 4 = (-9:ℤ) := by decide +kernel
private theorem lpChunk35_16_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 6 = (-9:ℤ) := by decide +kernel
private theorem lpChunk35_16_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 8 = (-7:ℤ) := by decide +kernel
private theorem lpChunk35_16_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 10 = (-9:ℤ) := by decide +kernel
private theorem lpChunk35_16_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 12 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_16_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 14 = (-5:ℤ) := by decide +kernel
private theorem lpChunk35_16_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 16 = (-14:ℤ) := by decide +kernel
private theorem lpChunk35_16_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 18 = (-18:ℤ) := by decide +kernel
private theorem lpChunk35_16_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 20 = (-18:ℤ) := by decide +kernel
private theorem lpChunk35_16_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 22 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_16_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 24 = (-18:ℤ) := by decide +kernel
private theorem lpChunk35_16_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 26 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_16_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 28 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_16_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 32 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_16_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 34 = (-18:ℤ) := by decide +kernel
private theorem lpChunk35_16_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 36 = (-18:ℤ) := by decide +kernel
private theorem lpChunk35_16_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 38 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_16_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 40 = (-18:ℤ) := by decide +kernel
private theorem lpChunk35_16_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 42 = (-5:ℤ) := by decide +kernel
private theorem lpChunk35_16_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 44 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_16_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 48 = (-27:ℤ) := by decide +kernel
private theorem lpChunk35_16_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 50 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_16_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 52 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_16_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 54 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_16_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 56 = (-18:ℤ) := by decide +kernel
private theorem lpChunk35_16_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 60 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_16_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_16_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 62 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_16_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 63 = (-6:ℤ) := by decide +kernel
private theorem lpAll35_16 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_16 j.val = lpChunkClaim35_16[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_16_0
  · exact lpChunk35_16_1
  · exact lpChunk35_16_2
  · exact lpChunk35_16_3
  · exact lpChunk35_16_4
  · exact lpChunk35_16_5
  · exact lpChunk35_16_6
  · exact lpChunk35_16_7
  · exact lpChunk35_16_8
  · exact lpChunk35_16_9
  · exact lpChunk35_16_10
  · exact lpChunk35_16_11
  · exact lpChunk35_16_12
  · exact lpChunk35_16_13
  · exact lpChunk35_16_14
  · exact lpChunk35_16_15
  · exact lpChunk35_16_16
  · exact lpChunk35_16_17
  · exact lpChunk35_16_18
  · exact lpChunk35_16_19
  · exact lpChunk35_16_20
  · exact lpChunk35_16_21
  · exact lpChunk35_16_22
  · exact lpChunk35_16_23
  · exact lpChunk35_16_24
  · exact lpChunk35_16_25
  · exact lpChunk35_16_26
  · exact lpChunk35_16_27
  · exact lpChunk35_16_28
  · exact lpChunk35_16_29
  · exact lpChunk35_16_30
  · exact lpChunk35_16_31
  · exact lpChunk35_16_32
  · exact lpChunk35_16_33
  · exact lpChunk35_16_34
  · exact lpChunk35_16_35
  · exact lpChunk35_16_36
  · exact lpChunk35_16_37
  · exact lpChunk35_16_38
  · exact lpChunk35_16_39
  · exact lpChunk35_16_40
  · exact lpChunk35_16_41
  · exact lpChunk35_16_42
  · exact lpChunk35_16_43
  · exact lpChunk35_16_44
  · exact lpChunk35_16_45
  · exact lpChunk35_16_46
  · exact lpChunk35_16_47
  · exact lpChunk35_16_48
  · exact lpChunk35_16_49
  · exact lpChunk35_16_50
  · exact lpChunk35_16_51
  · exact lpChunk35_16_52
  · exact lpChunk35_16_53
  · exact lpChunk35_16_54
  · exact lpChunk35_16_55
  · exact lpChunk35_16_56
  · exact lpChunk35_16_57
  · exact lpChunk35_16_58
  · exact lpChunk35_16_59
  · exact lpChunk35_16_60
  · exact lpChunk35_16_61
  · exact lpChunk35_16_62
  · exact lpChunk35_16_63
def lpNode35_16 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_16 := .leaf lpCombo35_16
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_16 lpCombo35_16 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_16[j]!)
    (by decide +kernel) lpAll35_16 (by decide +kernel))

#print axioms lpNode35_16

end UnionClosedBoundary.FiniteMask
