import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_45 : List ℤ := [-10, 0, -46, 0, -22, 0, -47, 0, -15, 0, -26, 0, -15, 0, -30, 0, -14, 0, -26, 0, -15, 0, -31, 0, -8, 0, -20, 0, -4, 0, -17, 0, -7, 0, -25, 0, -9, 0, -23, 0, -3, 0, -7, 0, -1, 0, -7, 0, -4, 0, -7, 0, -1, 0, -8, 0, 0, 0, 0, 0, 0, 0, -2, 0]
private theorem lpChunk35_45_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 0 = (-10:ℤ) := by decide +kernel
private theorem lpChunk35_45_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 2 = (-46:ℤ) := by decide +kernel
private theorem lpChunk35_45_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 4 = (-22:ℤ) := by decide +kernel
private theorem lpChunk35_45_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 6 = (-47:ℤ) := by decide +kernel
private theorem lpChunk35_45_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 8 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_45_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 10 = (-26:ℤ) := by decide +kernel
private theorem lpChunk35_45_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 12 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_45_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 14 = (-30:ℤ) := by decide +kernel
private theorem lpChunk35_45_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 16 = (-14:ℤ) := by decide +kernel
private theorem lpChunk35_45_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 18 = (-26:ℤ) := by decide +kernel
private theorem lpChunk35_45_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 20 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_45_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 22 = (-31:ℤ) := by decide +kernel
private theorem lpChunk35_45_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 24 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_45_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 26 = (-20:ℤ) := by decide +kernel
private theorem lpChunk35_45_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 28 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_45_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 30 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_45_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 32 = (-7:ℤ) := by decide +kernel
private theorem lpChunk35_45_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 34 = (-25:ℤ) := by decide +kernel
private theorem lpChunk35_45_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 36 = (-9:ℤ) := by decide +kernel
private theorem lpChunk35_45_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 38 = (-23:ℤ) := by decide +kernel
private theorem lpChunk35_45_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 40 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_45_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 42 = (-7:ℤ) := by decide +kernel
private theorem lpChunk35_45_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 44 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_45_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 46 = (-7:ℤ) := by decide +kernel
private theorem lpChunk35_45_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 48 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_45_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 50 = (-7:ℤ) := by decide +kernel
private theorem lpChunk35_45_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 52 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_45_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 54 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_45_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_45_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 62 = (-2:ℤ) := by decide +kernel
private theorem lpChunk35_45_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 63 = (0:ℤ) := by decide +kernel
private theorem lpAll35_45 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_45 j.val = lpChunkClaim35_45[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_45_0
  · exact lpChunk35_45_1
  · exact lpChunk35_45_2
  · exact lpChunk35_45_3
  · exact lpChunk35_45_4
  · exact lpChunk35_45_5
  · exact lpChunk35_45_6
  · exact lpChunk35_45_7
  · exact lpChunk35_45_8
  · exact lpChunk35_45_9
  · exact lpChunk35_45_10
  · exact lpChunk35_45_11
  · exact lpChunk35_45_12
  · exact lpChunk35_45_13
  · exact lpChunk35_45_14
  · exact lpChunk35_45_15
  · exact lpChunk35_45_16
  · exact lpChunk35_45_17
  · exact lpChunk35_45_18
  · exact lpChunk35_45_19
  · exact lpChunk35_45_20
  · exact lpChunk35_45_21
  · exact lpChunk35_45_22
  · exact lpChunk35_45_23
  · exact lpChunk35_45_24
  · exact lpChunk35_45_25
  · exact lpChunk35_45_26
  · exact lpChunk35_45_27
  · exact lpChunk35_45_28
  · exact lpChunk35_45_29
  · exact lpChunk35_45_30
  · exact lpChunk35_45_31
  · exact lpChunk35_45_32
  · exact lpChunk35_45_33
  · exact lpChunk35_45_34
  · exact lpChunk35_45_35
  · exact lpChunk35_45_36
  · exact lpChunk35_45_37
  · exact lpChunk35_45_38
  · exact lpChunk35_45_39
  · exact lpChunk35_45_40
  · exact lpChunk35_45_41
  · exact lpChunk35_45_42
  · exact lpChunk35_45_43
  · exact lpChunk35_45_44
  · exact lpChunk35_45_45
  · exact lpChunk35_45_46
  · exact lpChunk35_45_47
  · exact lpChunk35_45_48
  · exact lpChunk35_45_49
  · exact lpChunk35_45_50
  · exact lpChunk35_45_51
  · exact lpChunk35_45_52
  · exact lpChunk35_45_53
  · exact lpChunk35_45_54
  · exact lpChunk35_45_55
  · exact lpChunk35_45_56
  · exact lpChunk35_45_57
  · exact lpChunk35_45_58
  · exact lpChunk35_45_59
  · exact lpChunk35_45_60
  · exact lpChunk35_45_61
  · exact lpChunk35_45_62
  · exact lpChunk35_45_63
def lpNode35_45 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_45 := .leaf lpCombo35_45
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_45 lpCombo35_45 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_45[j]!)
    (by decide +kernel) lpAll35_45 (by decide +kernel))

#print axioms lpNode35_45

end UnionClosedBoundary.FiniteMask
