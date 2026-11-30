import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_50 : List ℤ := [-21, 0, -30, 0, -76, 0, -89, 0, -21, 0, -13, 0, -29, 0, -24, 0, -26, 0, -20, 0, -80, 0, -66, 0, -11, 0, -6, 0, -13, 0, -20, 0, -20, 0, -17, 0, -46, 0, -27, 0, -5, 0, 0, 0, -39, 0, -15, 0, -12, 0, -5, 0, -13, 0, -10, 0, 0, 0, 0, 0, -14, 0, -7, -2]
private theorem lpChunk35_50_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 0 = (-21:ℤ) := by decide +kernel
private theorem lpChunk35_50_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 2 = (-30:ℤ) := by decide +kernel
private theorem lpChunk35_50_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 4 = (-76:ℤ) := by decide +kernel
private theorem lpChunk35_50_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 6 = (-89:ℤ) := by decide +kernel
private theorem lpChunk35_50_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 8 = (-21:ℤ) := by decide +kernel
private theorem lpChunk35_50_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 10 = (-13:ℤ) := by decide +kernel
private theorem lpChunk35_50_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 12 = (-29:ℤ) := by decide +kernel
private theorem lpChunk35_50_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 14 = (-24:ℤ) := by decide +kernel
private theorem lpChunk35_50_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 16 = (-26:ℤ) := by decide +kernel
private theorem lpChunk35_50_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 18 = (-20:ℤ) := by decide +kernel
private theorem lpChunk35_50_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 20 = (-80:ℤ) := by decide +kernel
private theorem lpChunk35_50_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 22 = (-66:ℤ) := by decide +kernel
private theorem lpChunk35_50_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 24 = (-11:ℤ) := by decide +kernel
private theorem lpChunk35_50_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 26 = (-6:ℤ) := by decide +kernel
private theorem lpChunk35_50_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 28 = (-13:ℤ) := by decide +kernel
private theorem lpChunk35_50_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 30 = (-20:ℤ) := by decide +kernel
private theorem lpChunk35_50_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 32 = (-20:ℤ) := by decide +kernel
private theorem lpChunk35_50_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 34 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_50_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 36 = (-46:ℤ) := by decide +kernel
private theorem lpChunk35_50_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 38 = (-27:ℤ) := by decide +kernel
private theorem lpChunk35_50_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 40 = (-5:ℤ) := by decide +kernel
private theorem lpChunk35_50_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 44 = (-39:ℤ) := by decide +kernel
private theorem lpChunk35_50_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 46 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_50_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 48 = (-12:ℤ) := by decide +kernel
private theorem lpChunk35_50_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 50 = (-5:ℤ) := by decide +kernel
private theorem lpChunk35_50_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 52 = (-13:ℤ) := by decide +kernel
private theorem lpChunk35_50_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 54 = (-10:ℤ) := by decide +kernel
private theorem lpChunk35_50_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 60 = (-14:ℤ) := by decide +kernel
private theorem lpChunk35_50_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_50_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 62 = (-7:ℤ) := by decide +kernel
private theorem lpChunk35_50_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 63 = (-2:ℤ) := by decide +kernel
private theorem lpAll35_50 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_50 j.val = lpChunkClaim35_50[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_50_0
  · exact lpChunk35_50_1
  · exact lpChunk35_50_2
  · exact lpChunk35_50_3
  · exact lpChunk35_50_4
  · exact lpChunk35_50_5
  · exact lpChunk35_50_6
  · exact lpChunk35_50_7
  · exact lpChunk35_50_8
  · exact lpChunk35_50_9
  · exact lpChunk35_50_10
  · exact lpChunk35_50_11
  · exact lpChunk35_50_12
  · exact lpChunk35_50_13
  · exact lpChunk35_50_14
  · exact lpChunk35_50_15
  · exact lpChunk35_50_16
  · exact lpChunk35_50_17
  · exact lpChunk35_50_18
  · exact lpChunk35_50_19
  · exact lpChunk35_50_20
  · exact lpChunk35_50_21
  · exact lpChunk35_50_22
  · exact lpChunk35_50_23
  · exact lpChunk35_50_24
  · exact lpChunk35_50_25
  · exact lpChunk35_50_26
  · exact lpChunk35_50_27
  · exact lpChunk35_50_28
  · exact lpChunk35_50_29
  · exact lpChunk35_50_30
  · exact lpChunk35_50_31
  · exact lpChunk35_50_32
  · exact lpChunk35_50_33
  · exact lpChunk35_50_34
  · exact lpChunk35_50_35
  · exact lpChunk35_50_36
  · exact lpChunk35_50_37
  · exact lpChunk35_50_38
  · exact lpChunk35_50_39
  · exact lpChunk35_50_40
  · exact lpChunk35_50_41
  · exact lpChunk35_50_42
  · exact lpChunk35_50_43
  · exact lpChunk35_50_44
  · exact lpChunk35_50_45
  · exact lpChunk35_50_46
  · exact lpChunk35_50_47
  · exact lpChunk35_50_48
  · exact lpChunk35_50_49
  · exact lpChunk35_50_50
  · exact lpChunk35_50_51
  · exact lpChunk35_50_52
  · exact lpChunk35_50_53
  · exact lpChunk35_50_54
  · exact lpChunk35_50_55
  · exact lpChunk35_50_56
  · exact lpChunk35_50_57
  · exact lpChunk35_50_58
  · exact lpChunk35_50_59
  · exact lpChunk35_50_60
  · exact lpChunk35_50_61
  · exact lpChunk35_50_62
  · exact lpChunk35_50_63
def lpNode35_50 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_50 := .leaf lpCombo35_50
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_50 lpCombo35_50 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_50[j]!)
    (by decide +kernel) lpAll35_50 (by decide +kernel))

#print axioms lpNode35_50

end UnionClosedBoundary.FiniteMask
