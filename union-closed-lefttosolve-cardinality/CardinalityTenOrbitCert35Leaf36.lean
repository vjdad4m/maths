import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_36 : List ℤ := [-4, 0, 0, 0, -2, 0, 0, 0, -32, 0, -3, 0, -20, 0, -2, 0, -31, 0, -3, 0, -23, 0, -2, 0, -78, 0, -66, 0, -35, 0, -70, 0, 0, 0, 0, 0, 0, 0, 0, 0, -16, 0, 0, 0, -5, 0, 0, 0, -13, 0, 0, 0, -5, 0, -1, 0, -46, 0, -39, 0, -14, 0, -19, -23]
private theorem lpChunk35_36_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 0 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_36_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 4 = (-2:ℤ) := by decide +kernel
private theorem lpChunk35_36_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 6 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 8 = (-32:ℤ) := by decide +kernel
private theorem lpChunk35_36_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 10 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_36_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 12 = (-20:ℤ) := by decide +kernel
private theorem lpChunk35_36_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 14 = (-2:ℤ) := by decide +kernel
private theorem lpChunk35_36_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 16 = (-31:ℤ) := by decide +kernel
private theorem lpChunk35_36_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 18 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_36_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 20 = (-23:ℤ) := by decide +kernel
private theorem lpChunk35_36_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 22 = (-2:ℤ) := by decide +kernel
private theorem lpChunk35_36_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 24 = (-78:ℤ) := by decide +kernel
private theorem lpChunk35_36_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 26 = (-66:ℤ) := by decide +kernel
private theorem lpChunk35_36_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 28 = (-35:ℤ) := by decide +kernel
private theorem lpChunk35_36_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 30 = (-70:ℤ) := by decide +kernel
private theorem lpChunk35_36_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 40 = (-16:ℤ) := by decide +kernel
private theorem lpChunk35_36_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 44 = (-5:ℤ) := by decide +kernel
private theorem lpChunk35_36_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 48 = (-13:ℤ) := by decide +kernel
private theorem lpChunk35_36_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 52 = (-5:ℤ) := by decide +kernel
private theorem lpChunk35_36_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 54 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_36_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 56 = (-46:ℤ) := by decide +kernel
private theorem lpChunk35_36_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 58 = (-39:ℤ) := by decide +kernel
private theorem lpChunk35_36_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 60 = (-14:ℤ) := by decide +kernel
private theorem lpChunk35_36_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_36_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 62 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_36_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 63 = (-23:ℤ) := by decide +kernel
private theorem lpAll35_36 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_36 j.val = lpChunkClaim35_36[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_36_0
  · exact lpChunk35_36_1
  · exact lpChunk35_36_2
  · exact lpChunk35_36_3
  · exact lpChunk35_36_4
  · exact lpChunk35_36_5
  · exact lpChunk35_36_6
  · exact lpChunk35_36_7
  · exact lpChunk35_36_8
  · exact lpChunk35_36_9
  · exact lpChunk35_36_10
  · exact lpChunk35_36_11
  · exact lpChunk35_36_12
  · exact lpChunk35_36_13
  · exact lpChunk35_36_14
  · exact lpChunk35_36_15
  · exact lpChunk35_36_16
  · exact lpChunk35_36_17
  · exact lpChunk35_36_18
  · exact lpChunk35_36_19
  · exact lpChunk35_36_20
  · exact lpChunk35_36_21
  · exact lpChunk35_36_22
  · exact lpChunk35_36_23
  · exact lpChunk35_36_24
  · exact lpChunk35_36_25
  · exact lpChunk35_36_26
  · exact lpChunk35_36_27
  · exact lpChunk35_36_28
  · exact lpChunk35_36_29
  · exact lpChunk35_36_30
  · exact lpChunk35_36_31
  · exact lpChunk35_36_32
  · exact lpChunk35_36_33
  · exact lpChunk35_36_34
  · exact lpChunk35_36_35
  · exact lpChunk35_36_36
  · exact lpChunk35_36_37
  · exact lpChunk35_36_38
  · exact lpChunk35_36_39
  · exact lpChunk35_36_40
  · exact lpChunk35_36_41
  · exact lpChunk35_36_42
  · exact lpChunk35_36_43
  · exact lpChunk35_36_44
  · exact lpChunk35_36_45
  · exact lpChunk35_36_46
  · exact lpChunk35_36_47
  · exact lpChunk35_36_48
  · exact lpChunk35_36_49
  · exact lpChunk35_36_50
  · exact lpChunk35_36_51
  · exact lpChunk35_36_52
  · exact lpChunk35_36_53
  · exact lpChunk35_36_54
  · exact lpChunk35_36_55
  · exact lpChunk35_36_56
  · exact lpChunk35_36_57
  · exact lpChunk35_36_58
  · exact lpChunk35_36_59
  · exact lpChunk35_36_60
  · exact lpChunk35_36_61
  · exact lpChunk35_36_62
  · exact lpChunk35_36_63
def lpNode35_36 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_36 := .leaf lpCombo35_36
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_36 lpCombo35_36 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_36[j]!)
    (by decide +kernel) lpAll35_36 (by decide +kernel))

#print axioms lpNode35_36

end UnionClosedBoundary.FiniteMask
