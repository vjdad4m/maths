import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_35 : List ℤ := [-8, 0, -8, 0, -9, 0, -4, 0, -22, 0, -14, 0, -15, 0, -4, 0, -23, 0, -15, 0, -15, 0, -4, 0, -42, 0, -19, 0, -19, 0, -3, 0, -20, 0, -14, 0, -15, 0, -4, 0, -42, 0, -20, 0, -20, 0, -4, 0, -43, 0, -19, 0, -20, 0, -4, 0, -51, 0, -18, 0, -19, 0, -1, -1]
private theorem lpChunk35_35_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 0 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_35_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 2 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_35_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 4 = (-9:ℤ) := by decide +kernel
private theorem lpChunk35_35_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 6 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_35_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 8 = (-22:ℤ) := by decide +kernel
private theorem lpChunk35_35_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 10 = (-14:ℤ) := by decide +kernel
private theorem lpChunk35_35_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 12 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_35_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 14 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_35_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 16 = (-23:ℤ) := by decide +kernel
private theorem lpChunk35_35_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 18 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_35_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 20 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_35_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 22 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_35_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 24 = (-42:ℤ) := by decide +kernel
private theorem lpChunk35_35_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 26 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_35_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 28 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_35_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 30 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_35_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 32 = (-20:ℤ) := by decide +kernel
private theorem lpChunk35_35_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 34 = (-14:ℤ) := by decide +kernel
private theorem lpChunk35_35_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 36 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_35_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 38 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_35_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 40 = (-42:ℤ) := by decide +kernel
private theorem lpChunk35_35_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 42 = (-20:ℤ) := by decide +kernel
private theorem lpChunk35_35_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 44 = (-20:ℤ) := by decide +kernel
private theorem lpChunk35_35_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 46 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_35_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 48 = (-43:ℤ) := by decide +kernel
private theorem lpChunk35_35_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 50 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_35_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 52 = (-20:ℤ) := by decide +kernel
private theorem lpChunk35_35_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 54 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_35_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 56 = (-51:ℤ) := by decide +kernel
private theorem lpChunk35_35_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 58 = (-18:ℤ) := by decide +kernel
private theorem lpChunk35_35_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 60 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_35_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_35_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 62 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_35_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 63 = (-1:ℤ) := by decide +kernel
private theorem lpAll35_35 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_35 j.val = lpChunkClaim35_35[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_35_0
  · exact lpChunk35_35_1
  · exact lpChunk35_35_2
  · exact lpChunk35_35_3
  · exact lpChunk35_35_4
  · exact lpChunk35_35_5
  · exact lpChunk35_35_6
  · exact lpChunk35_35_7
  · exact lpChunk35_35_8
  · exact lpChunk35_35_9
  · exact lpChunk35_35_10
  · exact lpChunk35_35_11
  · exact lpChunk35_35_12
  · exact lpChunk35_35_13
  · exact lpChunk35_35_14
  · exact lpChunk35_35_15
  · exact lpChunk35_35_16
  · exact lpChunk35_35_17
  · exact lpChunk35_35_18
  · exact lpChunk35_35_19
  · exact lpChunk35_35_20
  · exact lpChunk35_35_21
  · exact lpChunk35_35_22
  · exact lpChunk35_35_23
  · exact lpChunk35_35_24
  · exact lpChunk35_35_25
  · exact lpChunk35_35_26
  · exact lpChunk35_35_27
  · exact lpChunk35_35_28
  · exact lpChunk35_35_29
  · exact lpChunk35_35_30
  · exact lpChunk35_35_31
  · exact lpChunk35_35_32
  · exact lpChunk35_35_33
  · exact lpChunk35_35_34
  · exact lpChunk35_35_35
  · exact lpChunk35_35_36
  · exact lpChunk35_35_37
  · exact lpChunk35_35_38
  · exact lpChunk35_35_39
  · exact lpChunk35_35_40
  · exact lpChunk35_35_41
  · exact lpChunk35_35_42
  · exact lpChunk35_35_43
  · exact lpChunk35_35_44
  · exact lpChunk35_35_45
  · exact lpChunk35_35_46
  · exact lpChunk35_35_47
  · exact lpChunk35_35_48
  · exact lpChunk35_35_49
  · exact lpChunk35_35_50
  · exact lpChunk35_35_51
  · exact lpChunk35_35_52
  · exact lpChunk35_35_53
  · exact lpChunk35_35_54
  · exact lpChunk35_35_55
  · exact lpChunk35_35_56
  · exact lpChunk35_35_57
  · exact lpChunk35_35_58
  · exact lpChunk35_35_59
  · exact lpChunk35_35_60
  · exact lpChunk35_35_61
  · exact lpChunk35_35_62
  · exact lpChunk35_35_63
def lpNode35_35 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_35 := .leaf lpCombo35_35
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_35 lpCombo35_35 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_35[j]!)
    (by decide +kernel) lpAll35_35 (by decide +kernel))

#print axioms lpNode35_35

end UnionClosedBoundary.FiniteMask
