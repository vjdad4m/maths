import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_46 : List ℤ := [-2, 0, -5, 0, -23, 0, -22, 0, -2, 0, 0, 0, -12, 0, -5, 0, -13, 0, -10, 0, -44, 0, -35, 0, -6, 0, 0, 0, -23, 0, -8, 0, -19, 0, -12, 0, -47, 0, -34, 0, -10, 0, -3, 0, -32, 0, -11, 0, -33, 0, -14, 0, -62, 0, -37, 0, -13, 0, -8, 0, -39, 0, -7, -8]
private theorem lpChunk35_46_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 0 = (-2:ℤ) := by decide +kernel
private theorem lpChunk35_46_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 2 = (-5:ℤ) := by decide +kernel
private theorem lpChunk35_46_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 4 = (-23:ℤ) := by decide +kernel
private theorem lpChunk35_46_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 6 = (-22:ℤ) := by decide +kernel
private theorem lpChunk35_46_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 8 = (-2:ℤ) := by decide +kernel
private theorem lpChunk35_46_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 12 = (-12:ℤ) := by decide +kernel
private theorem lpChunk35_46_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 14 = (-5:ℤ) := by decide +kernel
private theorem lpChunk35_46_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 16 = (-13:ℤ) := by decide +kernel
private theorem lpChunk35_46_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 18 = (-10:ℤ) := by decide +kernel
private theorem lpChunk35_46_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 20 = (-44:ℤ) := by decide +kernel
private theorem lpChunk35_46_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 22 = (-35:ℤ) := by decide +kernel
private theorem lpChunk35_46_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 24 = (-6:ℤ) := by decide +kernel
private theorem lpChunk35_46_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 28 = (-23:ℤ) := by decide +kernel
private theorem lpChunk35_46_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 30 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_46_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 32 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_46_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 34 = (-12:ℤ) := by decide +kernel
private theorem lpChunk35_46_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 36 = (-47:ℤ) := by decide +kernel
private theorem lpChunk35_46_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 38 = (-34:ℤ) := by decide +kernel
private theorem lpChunk35_46_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 40 = (-10:ℤ) := by decide +kernel
private theorem lpChunk35_46_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 42 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_46_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 44 = (-32:ℤ) := by decide +kernel
private theorem lpChunk35_46_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 46 = (-11:ℤ) := by decide +kernel
private theorem lpChunk35_46_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 48 = (-33:ℤ) := by decide +kernel
private theorem lpChunk35_46_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 50 = (-14:ℤ) := by decide +kernel
private theorem lpChunk35_46_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 52 = (-62:ℤ) := by decide +kernel
private theorem lpChunk35_46_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 54 = (-37:ℤ) := by decide +kernel
private theorem lpChunk35_46_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 56 = (-13:ℤ) := by decide +kernel
private theorem lpChunk35_46_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 58 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_46_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 60 = (-39:ℤ) := by decide +kernel
private theorem lpChunk35_46_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_46_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 62 = (-7:ℤ) := by decide +kernel
private theorem lpChunk35_46_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 63 = (-8:ℤ) := by decide +kernel
private theorem lpAll35_46 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_46 j.val = lpChunkClaim35_46[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_46_0
  · exact lpChunk35_46_1
  · exact lpChunk35_46_2
  · exact lpChunk35_46_3
  · exact lpChunk35_46_4
  · exact lpChunk35_46_5
  · exact lpChunk35_46_6
  · exact lpChunk35_46_7
  · exact lpChunk35_46_8
  · exact lpChunk35_46_9
  · exact lpChunk35_46_10
  · exact lpChunk35_46_11
  · exact lpChunk35_46_12
  · exact lpChunk35_46_13
  · exact lpChunk35_46_14
  · exact lpChunk35_46_15
  · exact lpChunk35_46_16
  · exact lpChunk35_46_17
  · exact lpChunk35_46_18
  · exact lpChunk35_46_19
  · exact lpChunk35_46_20
  · exact lpChunk35_46_21
  · exact lpChunk35_46_22
  · exact lpChunk35_46_23
  · exact lpChunk35_46_24
  · exact lpChunk35_46_25
  · exact lpChunk35_46_26
  · exact lpChunk35_46_27
  · exact lpChunk35_46_28
  · exact lpChunk35_46_29
  · exact lpChunk35_46_30
  · exact lpChunk35_46_31
  · exact lpChunk35_46_32
  · exact lpChunk35_46_33
  · exact lpChunk35_46_34
  · exact lpChunk35_46_35
  · exact lpChunk35_46_36
  · exact lpChunk35_46_37
  · exact lpChunk35_46_38
  · exact lpChunk35_46_39
  · exact lpChunk35_46_40
  · exact lpChunk35_46_41
  · exact lpChunk35_46_42
  · exact lpChunk35_46_43
  · exact lpChunk35_46_44
  · exact lpChunk35_46_45
  · exact lpChunk35_46_46
  · exact lpChunk35_46_47
  · exact lpChunk35_46_48
  · exact lpChunk35_46_49
  · exact lpChunk35_46_50
  · exact lpChunk35_46_51
  · exact lpChunk35_46_52
  · exact lpChunk35_46_53
  · exact lpChunk35_46_54
  · exact lpChunk35_46_55
  · exact lpChunk35_46_56
  · exact lpChunk35_46_57
  · exact lpChunk35_46_58
  · exact lpChunk35_46_59
  · exact lpChunk35_46_60
  · exact lpChunk35_46_61
  · exact lpChunk35_46_62
  · exact lpChunk35_46_63
def lpNode35_46 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_46 := .leaf lpCombo35_46
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_46 lpCombo35_46 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_46[j]!)
    (by decide +kernel) lpAll35_46 (by decide +kernel))

#print axioms lpNode35_46

end UnionClosedBoundary.FiniteMask
