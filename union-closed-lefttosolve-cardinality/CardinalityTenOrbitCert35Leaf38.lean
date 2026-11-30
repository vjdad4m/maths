import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_38 : List ℤ := [-32, 0, -42, 0, -57, 0, -47, 0, -38, 0, -34, 0, -22, 0, -20, 0, -47, 0, -42, 0, -42, 0, -14, 0, -19, 0, -12, 0, -6, 0, -2, 0, -49, 0, -31, 0, -43, 0, -12, 0, -21, 0, -13, 0, -6, 0, -2, 0, -33, 0, -11, 0, -14, 0, 0, 0, -4, 0, -1, 0, -1, 0, 0, 0]
private theorem lpChunk35_38_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 0 = (-32:ℤ) := by decide +kernel
private theorem lpChunk35_38_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 2 = (-42:ℤ) := by decide +kernel
private theorem lpChunk35_38_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 4 = (-57:ℤ) := by decide +kernel
private theorem lpChunk35_38_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 6 = (-47:ℤ) := by decide +kernel
private theorem lpChunk35_38_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 8 = (-38:ℤ) := by decide +kernel
private theorem lpChunk35_38_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 10 = (-34:ℤ) := by decide +kernel
private theorem lpChunk35_38_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 12 = (-22:ℤ) := by decide +kernel
private theorem lpChunk35_38_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 14 = (-20:ℤ) := by decide +kernel
private theorem lpChunk35_38_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 16 = (-47:ℤ) := by decide +kernel
private theorem lpChunk35_38_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 18 = (-42:ℤ) := by decide +kernel
private theorem lpChunk35_38_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 20 = (-42:ℤ) := by decide +kernel
private theorem lpChunk35_38_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 22 = (-14:ℤ) := by decide +kernel
private theorem lpChunk35_38_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 24 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_38_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 26 = (-12:ℤ) := by decide +kernel
private theorem lpChunk35_38_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 28 = (-6:ℤ) := by decide +kernel
private theorem lpChunk35_38_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 30 = (-2:ℤ) := by decide +kernel
private theorem lpChunk35_38_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 32 = (-49:ℤ) := by decide +kernel
private theorem lpChunk35_38_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 34 = (-31:ℤ) := by decide +kernel
private theorem lpChunk35_38_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 36 = (-43:ℤ) := by decide +kernel
private theorem lpChunk35_38_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 38 = (-12:ℤ) := by decide +kernel
private theorem lpChunk35_38_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 40 = (-21:ℤ) := by decide +kernel
private theorem lpChunk35_38_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 42 = (-13:ℤ) := by decide +kernel
private theorem lpChunk35_38_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 44 = (-6:ℤ) := by decide +kernel
private theorem lpChunk35_38_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 46 = (-2:ℤ) := by decide +kernel
private theorem lpChunk35_38_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 48 = (-33:ℤ) := by decide +kernel
private theorem lpChunk35_38_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 50 = (-11:ℤ) := by decide +kernel
private theorem lpChunk35_38_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 52 = (-14:ℤ) := by decide +kernel
private theorem lpChunk35_38_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 56 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_38_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 58 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_38_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 60 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_38_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_38_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 63 = (0:ℤ) := by decide +kernel
private theorem lpAll35_38 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_38 j.val = lpChunkClaim35_38[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_38_0
  · exact lpChunk35_38_1
  · exact lpChunk35_38_2
  · exact lpChunk35_38_3
  · exact lpChunk35_38_4
  · exact lpChunk35_38_5
  · exact lpChunk35_38_6
  · exact lpChunk35_38_7
  · exact lpChunk35_38_8
  · exact lpChunk35_38_9
  · exact lpChunk35_38_10
  · exact lpChunk35_38_11
  · exact lpChunk35_38_12
  · exact lpChunk35_38_13
  · exact lpChunk35_38_14
  · exact lpChunk35_38_15
  · exact lpChunk35_38_16
  · exact lpChunk35_38_17
  · exact lpChunk35_38_18
  · exact lpChunk35_38_19
  · exact lpChunk35_38_20
  · exact lpChunk35_38_21
  · exact lpChunk35_38_22
  · exact lpChunk35_38_23
  · exact lpChunk35_38_24
  · exact lpChunk35_38_25
  · exact lpChunk35_38_26
  · exact lpChunk35_38_27
  · exact lpChunk35_38_28
  · exact lpChunk35_38_29
  · exact lpChunk35_38_30
  · exact lpChunk35_38_31
  · exact lpChunk35_38_32
  · exact lpChunk35_38_33
  · exact lpChunk35_38_34
  · exact lpChunk35_38_35
  · exact lpChunk35_38_36
  · exact lpChunk35_38_37
  · exact lpChunk35_38_38
  · exact lpChunk35_38_39
  · exact lpChunk35_38_40
  · exact lpChunk35_38_41
  · exact lpChunk35_38_42
  · exact lpChunk35_38_43
  · exact lpChunk35_38_44
  · exact lpChunk35_38_45
  · exact lpChunk35_38_46
  · exact lpChunk35_38_47
  · exact lpChunk35_38_48
  · exact lpChunk35_38_49
  · exact lpChunk35_38_50
  · exact lpChunk35_38_51
  · exact lpChunk35_38_52
  · exact lpChunk35_38_53
  · exact lpChunk35_38_54
  · exact lpChunk35_38_55
  · exact lpChunk35_38_56
  · exact lpChunk35_38_57
  · exact lpChunk35_38_58
  · exact lpChunk35_38_59
  · exact lpChunk35_38_60
  · exact lpChunk35_38_61
  · exact lpChunk35_38_62
  · exact lpChunk35_38_63
def lpNode35_38 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_38 := .leaf lpCombo35_38
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_38 lpCombo35_38 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_38[j]!)
    (by decide +kernel) lpAll35_38 (by decide +kernel))

#print axioms lpNode35_38

end UnionClosedBoundary.FiniteMask
