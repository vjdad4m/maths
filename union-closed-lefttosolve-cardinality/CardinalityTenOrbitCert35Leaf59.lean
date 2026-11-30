import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_59 : List ℤ := [-7, 0, -36, 0, -6, 0, -34, 0, -10, 0, -53, 0, -6, 0, -34, 0, -11, 0, -25, 0, -3, 0, -24, 0, -21, 0, -41, 0, -9, 0, -38, 0, -3, 0, -12, 0, 0, 0, -6, 0, -3, 0, -25, 0, 0, 0, -12, 0, -1, 0, -8, 0, 0, 0, -6, 0, -3, 0, -19, 0, -1, 0, -11, -6]
private theorem lpChunk35_59_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 0 = (-7:ℤ) := by decide +kernel
private theorem lpChunk35_59_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 2 = (-36:ℤ) := by decide +kernel
private theorem lpChunk35_59_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 4 = (-6:ℤ) := by decide +kernel
private theorem lpChunk35_59_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 6 = (-34:ℤ) := by decide +kernel
private theorem lpChunk35_59_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 8 = (-10:ℤ) := by decide +kernel
private theorem lpChunk35_59_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 10 = (-53:ℤ) := by decide +kernel
private theorem lpChunk35_59_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 12 = (-6:ℤ) := by decide +kernel
private theorem lpChunk35_59_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 14 = (-34:ℤ) := by decide +kernel
private theorem lpChunk35_59_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 16 = (-11:ℤ) := by decide +kernel
private theorem lpChunk35_59_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 18 = (-25:ℤ) := by decide +kernel
private theorem lpChunk35_59_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 20 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_59_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 22 = (-24:ℤ) := by decide +kernel
private theorem lpChunk35_59_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 24 = (-21:ℤ) := by decide +kernel
private theorem lpChunk35_59_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 26 = (-41:ℤ) := by decide +kernel
private theorem lpChunk35_59_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 28 = (-9:ℤ) := by decide +kernel
private theorem lpChunk35_59_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 30 = (-38:ℤ) := by decide +kernel
private theorem lpChunk35_59_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 32 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_59_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 34 = (-12:ℤ) := by decide +kernel
private theorem lpChunk35_59_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 38 = (-6:ℤ) := by decide +kernel
private theorem lpChunk35_59_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 40 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_59_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 42 = (-25:ℤ) := by decide +kernel
private theorem lpChunk35_59_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 46 = (-12:ℤ) := by decide +kernel
private theorem lpChunk35_59_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 48 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_59_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 50 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_59_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 54 = (-6:ℤ) := by decide +kernel
private theorem lpChunk35_59_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 56 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_59_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 58 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_59_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 60 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_59_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_59_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 62 = (-11:ℤ) := by decide +kernel
private theorem lpChunk35_59_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 63 = (-6:ℤ) := by decide +kernel
private theorem lpAll35_59 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_59 j.val = lpChunkClaim35_59[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_59_0
  · exact lpChunk35_59_1
  · exact lpChunk35_59_2
  · exact lpChunk35_59_3
  · exact lpChunk35_59_4
  · exact lpChunk35_59_5
  · exact lpChunk35_59_6
  · exact lpChunk35_59_7
  · exact lpChunk35_59_8
  · exact lpChunk35_59_9
  · exact lpChunk35_59_10
  · exact lpChunk35_59_11
  · exact lpChunk35_59_12
  · exact lpChunk35_59_13
  · exact lpChunk35_59_14
  · exact lpChunk35_59_15
  · exact lpChunk35_59_16
  · exact lpChunk35_59_17
  · exact lpChunk35_59_18
  · exact lpChunk35_59_19
  · exact lpChunk35_59_20
  · exact lpChunk35_59_21
  · exact lpChunk35_59_22
  · exact lpChunk35_59_23
  · exact lpChunk35_59_24
  · exact lpChunk35_59_25
  · exact lpChunk35_59_26
  · exact lpChunk35_59_27
  · exact lpChunk35_59_28
  · exact lpChunk35_59_29
  · exact lpChunk35_59_30
  · exact lpChunk35_59_31
  · exact lpChunk35_59_32
  · exact lpChunk35_59_33
  · exact lpChunk35_59_34
  · exact lpChunk35_59_35
  · exact lpChunk35_59_36
  · exact lpChunk35_59_37
  · exact lpChunk35_59_38
  · exact lpChunk35_59_39
  · exact lpChunk35_59_40
  · exact lpChunk35_59_41
  · exact lpChunk35_59_42
  · exact lpChunk35_59_43
  · exact lpChunk35_59_44
  · exact lpChunk35_59_45
  · exact lpChunk35_59_46
  · exact lpChunk35_59_47
  · exact lpChunk35_59_48
  · exact lpChunk35_59_49
  · exact lpChunk35_59_50
  · exact lpChunk35_59_51
  · exact lpChunk35_59_52
  · exact lpChunk35_59_53
  · exact lpChunk35_59_54
  · exact lpChunk35_59_55
  · exact lpChunk35_59_56
  · exact lpChunk35_59_57
  · exact lpChunk35_59_58
  · exact lpChunk35_59_59
  · exact lpChunk35_59_60
  · exact lpChunk35_59_61
  · exact lpChunk35_59_62
  · exact lpChunk35_59_63
def lpNode35_59 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_59 := .leaf lpCombo35_59
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_59 lpCombo35_59 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_59[j]!)
    (by decide +kernel) lpAll35_59 (by decide +kernel))

#print axioms lpNode35_59

end UnionClosedBoundary.FiniteMask
