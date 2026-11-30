import CardinalityTenOrbitCert322Data
import CardinalityTenOrbitCert322Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim322_7 : List ℤ := [-6, -10, -11, -7, -9, -8, -5, -2, -11, -5, -5, -1, -9, -2, -2, 0, -10, -11, -11, -6, -11, -2, -2, 0, -11, -2, -2, 0, -6, 0, 0, 0, -10, -11, -12, -5, -11, -2, -2, 0, -13, -2, -2, 0, -5, 0, 0, 0, -14, -4, -4, 0, -4, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0]
private theorem lpChunk322_7_0 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 0 = (-6:ℤ) := by decide +kernel
private theorem lpChunk322_7_1 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 1 = (-10:ℤ) := by decide +kernel
private theorem lpChunk322_7_2 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 2 = (-11:ℤ) := by decide +kernel
private theorem lpChunk322_7_3 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 3 = (-7:ℤ) := by decide +kernel
private theorem lpChunk322_7_4 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 4 = (-9:ℤ) := by decide +kernel
private theorem lpChunk322_7_5 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 5 = (-8:ℤ) := by decide +kernel
private theorem lpChunk322_7_6 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 6 = (-5:ℤ) := by decide +kernel
private theorem lpChunk322_7_7 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 7 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_7_8 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 8 = (-11:ℤ) := by decide +kernel
private theorem lpChunk322_7_9 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 9 = (-5:ℤ) := by decide +kernel
private theorem lpChunk322_7_10 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 10 = (-5:ℤ) := by decide +kernel
private theorem lpChunk322_7_11 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 11 = (-1:ℤ) := by decide +kernel
private theorem lpChunk322_7_12 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 12 = (-9:ℤ) := by decide +kernel
private theorem lpChunk322_7_13 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 13 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_7_14 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 14 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_7_15 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_7_16 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 16 = (-10:ℤ) := by decide +kernel
private theorem lpChunk322_7_17 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 17 = (-11:ℤ) := by decide +kernel
private theorem lpChunk322_7_18 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 18 = (-11:ℤ) := by decide +kernel
private theorem lpChunk322_7_19 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 19 = (-6:ℤ) := by decide +kernel
private theorem lpChunk322_7_20 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 20 = (-11:ℤ) := by decide +kernel
private theorem lpChunk322_7_21 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 21 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_7_22 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 22 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_7_23 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_7_24 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 24 = (-11:ℤ) := by decide +kernel
private theorem lpChunk322_7_25 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 25 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_7_26 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 26 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_7_27 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_7_28 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 28 = (-6:ℤ) := by decide +kernel
private theorem lpChunk322_7_29 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_7_30 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_7_31 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_7_32 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 32 = (-10:ℤ) := by decide +kernel
private theorem lpChunk322_7_33 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 33 = (-11:ℤ) := by decide +kernel
private theorem lpChunk322_7_34 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 34 = (-12:ℤ) := by decide +kernel
private theorem lpChunk322_7_35 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 35 = (-5:ℤ) := by decide +kernel
private theorem lpChunk322_7_36 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 36 = (-11:ℤ) := by decide +kernel
private theorem lpChunk322_7_37 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 37 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_7_38 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 38 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_7_39 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_7_40 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 40 = (-13:ℤ) := by decide +kernel
private theorem lpChunk322_7_41 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 41 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_7_42 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 42 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_7_43 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_7_44 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 44 = (-5:ℤ) := by decide +kernel
private theorem lpChunk322_7_45 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_7_46 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_7_47 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_7_48 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 48 = (-14:ℤ) := by decide +kernel
private theorem lpChunk322_7_49 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 49 = (-4:ℤ) := by decide +kernel
private theorem lpChunk322_7_50 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 50 = (-4:ℤ) := by decide +kernel
private theorem lpChunk322_7_51 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_7_52 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 52 = (-4:ℤ) := by decide +kernel
private theorem lpChunk322_7_53 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_7_54 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_7_55 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_7_56 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 56 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_7_57 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_7_58 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_7_59 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_7_60 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 60 = (-2:ℤ) := by decide +kernel
private theorem lpChunk322_7_61 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_7_62 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk322_7_63 : lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 63 = (0:ℤ) := by decide +kernel
private theorem lpAll322_7 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask322 lpCombo322_7 j.val = lpChunkClaim322_7[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk322_7_0
  · exact lpChunk322_7_1
  · exact lpChunk322_7_2
  · exact lpChunk322_7_3
  · exact lpChunk322_7_4
  · exact lpChunk322_7_5
  · exact lpChunk322_7_6
  · exact lpChunk322_7_7
  · exact lpChunk322_7_8
  · exact lpChunk322_7_9
  · exact lpChunk322_7_10
  · exact lpChunk322_7_11
  · exact lpChunk322_7_12
  · exact lpChunk322_7_13
  · exact lpChunk322_7_14
  · exact lpChunk322_7_15
  · exact lpChunk322_7_16
  · exact lpChunk322_7_17
  · exact lpChunk322_7_18
  · exact lpChunk322_7_19
  · exact lpChunk322_7_20
  · exact lpChunk322_7_21
  · exact lpChunk322_7_22
  · exact lpChunk322_7_23
  · exact lpChunk322_7_24
  · exact lpChunk322_7_25
  · exact lpChunk322_7_26
  · exact lpChunk322_7_27
  · exact lpChunk322_7_28
  · exact lpChunk322_7_29
  · exact lpChunk322_7_30
  · exact lpChunk322_7_31
  · exact lpChunk322_7_32
  · exact lpChunk322_7_33
  · exact lpChunk322_7_34
  · exact lpChunk322_7_35
  · exact lpChunk322_7_36
  · exact lpChunk322_7_37
  · exact lpChunk322_7_38
  · exact lpChunk322_7_39
  · exact lpChunk322_7_40
  · exact lpChunk322_7_41
  · exact lpChunk322_7_42
  · exact lpChunk322_7_43
  · exact lpChunk322_7_44
  · exact lpChunk322_7_45
  · exact lpChunk322_7_46
  · exact lpChunk322_7_47
  · exact lpChunk322_7_48
  · exact lpChunk322_7_49
  · exact lpChunk322_7_50
  · exact lpChunk322_7_51
  · exact lpChunk322_7_52
  · exact lpChunk322_7_53
  · exact lpChunk322_7_54
  · exact lpChunk322_7_55
  · exact lpChunk322_7_56
  · exact lpChunk322_7_57
  · exact lpChunk322_7_58
  · exact lpChunk322_7_59
  · exact lpChunk322_7_60
  · exact lpChunk322_7_61
  · exact lpChunk322_7_62
  · exact lpChunk322_7_63
def lpNode322_7 : ShapeUnsat 10 tenOrbitShape322 lpAssume322_7 := .leaf lpCombo322_7
  (lpPass_from_cached_chunks tenOrbitShape322 (shapeKnown 10 tenOrbitShape322) lpAssume322_7 lpCombo322_7 tenOrbitSlotMask322 tenOrbitSlotMask322_checked (fun j => lpChunkClaim322_7[j]!)
    (by decide +kernel) lpAll322_7 (by decide +kernel))

#print axioms lpNode322_7

end UnionClosedBoundary.FiniteMask
