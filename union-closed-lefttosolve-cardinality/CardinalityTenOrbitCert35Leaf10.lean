import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_10 : List ℤ := [-7, 0, -30, 0, -28, 0, -41, 0, -8, 0, -19, 0, -21, 0, -39, 0, 0, 0, -11, 0, -6, 0, -15, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, -11, 0, -6, 0, -15, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem lpChunk35_10_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 0 = (-7:ℤ) := by decide +kernel
private theorem lpChunk35_10_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 2 = (-30:ℤ) := by decide +kernel
private theorem lpChunk35_10_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 4 = (-28:ℤ) := by decide +kernel
private theorem lpChunk35_10_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 6 = (-41:ℤ) := by decide +kernel
private theorem lpChunk35_10_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 8 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_10_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 10 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_10_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 12 = (-21:ℤ) := by decide +kernel
private theorem lpChunk35_10_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 14 = (-39:ℤ) := by decide +kernel
private theorem lpChunk35_10_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 18 = (-11:ℤ) := by decide +kernel
private theorem lpChunk35_10_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 20 = (-6:ℤ) := by decide +kernel
private theorem lpChunk35_10_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 22 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_10_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 30 = (-12:ℤ) := by decide +kernel
private theorem lpChunk35_10_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 34 = (-11:ℤ) := by decide +kernel
private theorem lpChunk35_10_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 36 = (-6:ℤ) := by decide +kernel
private theorem lpChunk35_10_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 38 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_10_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 46 = (-12:ℤ) := by decide +kernel
private theorem lpChunk35_10_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_10_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 63 = (0:ℤ) := by decide +kernel
private theorem lpAll35_10 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_10 j.val = lpChunkClaim35_10[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_10_0
  · exact lpChunk35_10_1
  · exact lpChunk35_10_2
  · exact lpChunk35_10_3
  · exact lpChunk35_10_4
  · exact lpChunk35_10_5
  · exact lpChunk35_10_6
  · exact lpChunk35_10_7
  · exact lpChunk35_10_8
  · exact lpChunk35_10_9
  · exact lpChunk35_10_10
  · exact lpChunk35_10_11
  · exact lpChunk35_10_12
  · exact lpChunk35_10_13
  · exact lpChunk35_10_14
  · exact lpChunk35_10_15
  · exact lpChunk35_10_16
  · exact lpChunk35_10_17
  · exact lpChunk35_10_18
  · exact lpChunk35_10_19
  · exact lpChunk35_10_20
  · exact lpChunk35_10_21
  · exact lpChunk35_10_22
  · exact lpChunk35_10_23
  · exact lpChunk35_10_24
  · exact lpChunk35_10_25
  · exact lpChunk35_10_26
  · exact lpChunk35_10_27
  · exact lpChunk35_10_28
  · exact lpChunk35_10_29
  · exact lpChunk35_10_30
  · exact lpChunk35_10_31
  · exact lpChunk35_10_32
  · exact lpChunk35_10_33
  · exact lpChunk35_10_34
  · exact lpChunk35_10_35
  · exact lpChunk35_10_36
  · exact lpChunk35_10_37
  · exact lpChunk35_10_38
  · exact lpChunk35_10_39
  · exact lpChunk35_10_40
  · exact lpChunk35_10_41
  · exact lpChunk35_10_42
  · exact lpChunk35_10_43
  · exact lpChunk35_10_44
  · exact lpChunk35_10_45
  · exact lpChunk35_10_46
  · exact lpChunk35_10_47
  · exact lpChunk35_10_48
  · exact lpChunk35_10_49
  · exact lpChunk35_10_50
  · exact lpChunk35_10_51
  · exact lpChunk35_10_52
  · exact lpChunk35_10_53
  · exact lpChunk35_10_54
  · exact lpChunk35_10_55
  · exact lpChunk35_10_56
  · exact lpChunk35_10_57
  · exact lpChunk35_10_58
  · exact lpChunk35_10_59
  · exact lpChunk35_10_60
  · exact lpChunk35_10_61
  · exact lpChunk35_10_62
  · exact lpChunk35_10_63
def lpNode35_10 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_10 := .leaf lpCombo35_10
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_10 lpCombo35_10 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_10[j]!)
    (by decide +kernel) lpAll35_10 (by decide +kernel))

#print axioms lpNode35_10

end UnionClosedBoundary.FiniteMask
