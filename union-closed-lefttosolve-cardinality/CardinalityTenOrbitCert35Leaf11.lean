import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_11 : List ℤ := [-1, 0, -3, 0, -18, 0, -28, 0, -3, 0, -1, 0, -21, 0, -11, 0, -3, 0, -1, 0, -21, 0, -11, 0, -1, 0, -1, 0, -9, 0, -11, 0, -3, 0, -1, 0, -21, 0, -11, 0, -1, 0, -1, 0, -9, 0, -12, 0, -1, 0, -1, 0, -9, 0, -11, 0, -1, 0, 0, 0, -7, 0, -7, 0]
private theorem lpChunk35_11_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_11_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 2 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_11_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 4 = (-18:ℤ) := by decide +kernel
private theorem lpChunk35_11_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 6 = (-28:ℤ) := by decide +kernel
private theorem lpChunk35_11_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 8 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_11_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 10 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_11_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 12 = (-21:ℤ) := by decide +kernel
private theorem lpChunk35_11_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 14 = (-11:ℤ) := by decide +kernel
private theorem lpChunk35_11_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 16 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_11_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 18 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_11_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 20 = (-21:ℤ) := by decide +kernel
private theorem lpChunk35_11_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 22 = (-11:ℤ) := by decide +kernel
private theorem lpChunk35_11_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 24 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_11_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 26 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_11_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 28 = (-9:ℤ) := by decide +kernel
private theorem lpChunk35_11_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 30 = (-11:ℤ) := by decide +kernel
private theorem lpChunk35_11_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 32 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_11_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 34 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_11_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 36 = (-21:ℤ) := by decide +kernel
private theorem lpChunk35_11_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 38 = (-11:ℤ) := by decide +kernel
private theorem lpChunk35_11_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 40 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_11_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 42 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_11_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 44 = (-9:ℤ) := by decide +kernel
private theorem lpChunk35_11_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 46 = (-12:ℤ) := by decide +kernel
private theorem lpChunk35_11_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 48 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_11_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 50 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_11_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 52 = (-9:ℤ) := by decide +kernel
private theorem lpChunk35_11_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 54 = (-11:ℤ) := by decide +kernel
private theorem lpChunk35_11_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 56 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_11_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 60 = (-7:ℤ) := by decide +kernel
private theorem lpChunk35_11_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_11_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 62 = (-7:ℤ) := by decide +kernel
private theorem lpChunk35_11_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 63 = (0:ℤ) := by decide +kernel
private theorem lpAll35_11 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_11 j.val = lpChunkClaim35_11[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_11_0
  · exact lpChunk35_11_1
  · exact lpChunk35_11_2
  · exact lpChunk35_11_3
  · exact lpChunk35_11_4
  · exact lpChunk35_11_5
  · exact lpChunk35_11_6
  · exact lpChunk35_11_7
  · exact lpChunk35_11_8
  · exact lpChunk35_11_9
  · exact lpChunk35_11_10
  · exact lpChunk35_11_11
  · exact lpChunk35_11_12
  · exact lpChunk35_11_13
  · exact lpChunk35_11_14
  · exact lpChunk35_11_15
  · exact lpChunk35_11_16
  · exact lpChunk35_11_17
  · exact lpChunk35_11_18
  · exact lpChunk35_11_19
  · exact lpChunk35_11_20
  · exact lpChunk35_11_21
  · exact lpChunk35_11_22
  · exact lpChunk35_11_23
  · exact lpChunk35_11_24
  · exact lpChunk35_11_25
  · exact lpChunk35_11_26
  · exact lpChunk35_11_27
  · exact lpChunk35_11_28
  · exact lpChunk35_11_29
  · exact lpChunk35_11_30
  · exact lpChunk35_11_31
  · exact lpChunk35_11_32
  · exact lpChunk35_11_33
  · exact lpChunk35_11_34
  · exact lpChunk35_11_35
  · exact lpChunk35_11_36
  · exact lpChunk35_11_37
  · exact lpChunk35_11_38
  · exact lpChunk35_11_39
  · exact lpChunk35_11_40
  · exact lpChunk35_11_41
  · exact lpChunk35_11_42
  · exact lpChunk35_11_43
  · exact lpChunk35_11_44
  · exact lpChunk35_11_45
  · exact lpChunk35_11_46
  · exact lpChunk35_11_47
  · exact lpChunk35_11_48
  · exact lpChunk35_11_49
  · exact lpChunk35_11_50
  · exact lpChunk35_11_51
  · exact lpChunk35_11_52
  · exact lpChunk35_11_53
  · exact lpChunk35_11_54
  · exact lpChunk35_11_55
  · exact lpChunk35_11_56
  · exact lpChunk35_11_57
  · exact lpChunk35_11_58
  · exact lpChunk35_11_59
  · exact lpChunk35_11_60
  · exact lpChunk35_11_61
  · exact lpChunk35_11_62
  · exact lpChunk35_11_63
def lpNode35_11 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_11 := .leaf lpCombo35_11
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_11 lpCombo35_11 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_11[j]!)
    (by decide +kernel) lpAll35_11 (by decide +kernel))

#print axioms lpNode35_11

end UnionClosedBoundary.FiniteMask
