import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_56 : List ℤ := [-15, 0, -10, 0, -22, 0, -16, 0, -40, 0, -26, 0, -36, 0, -8, 0, -31, 0, -16, 0, -30, 0, -6, 0, -58, 0, -21, 0, -34, 0, -5, 0, -32, 0, -17, 0, -31, 0, -7, 0, -58, 0, -21, 0, -34, 0, -5, 0, -46, 0, -14, 0, -28, 0, -4, 0, -58, 0, -13, 0, -27, 0, -2, -2]
private theorem lpChunk35_56_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 0 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_56_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 2 = (-10:ℤ) := by decide +kernel
private theorem lpChunk35_56_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 4 = (-22:ℤ) := by decide +kernel
private theorem lpChunk35_56_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 6 = (-16:ℤ) := by decide +kernel
private theorem lpChunk35_56_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 8 = (-40:ℤ) := by decide +kernel
private theorem lpChunk35_56_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 10 = (-26:ℤ) := by decide +kernel
private theorem lpChunk35_56_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 12 = (-36:ℤ) := by decide +kernel
private theorem lpChunk35_56_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 14 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_56_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 16 = (-31:ℤ) := by decide +kernel
private theorem lpChunk35_56_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 18 = (-16:ℤ) := by decide +kernel
private theorem lpChunk35_56_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 20 = (-30:ℤ) := by decide +kernel
private theorem lpChunk35_56_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 22 = (-6:ℤ) := by decide +kernel
private theorem lpChunk35_56_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 24 = (-58:ℤ) := by decide +kernel
private theorem lpChunk35_56_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 26 = (-21:ℤ) := by decide +kernel
private theorem lpChunk35_56_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 28 = (-34:ℤ) := by decide +kernel
private theorem lpChunk35_56_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 30 = (-5:ℤ) := by decide +kernel
private theorem lpChunk35_56_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 32 = (-32:ℤ) := by decide +kernel
private theorem lpChunk35_56_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 34 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_56_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 36 = (-31:ℤ) := by decide +kernel
private theorem lpChunk35_56_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 38 = (-7:ℤ) := by decide +kernel
private theorem lpChunk35_56_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 40 = (-58:ℤ) := by decide +kernel
private theorem lpChunk35_56_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 42 = (-21:ℤ) := by decide +kernel
private theorem lpChunk35_56_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 44 = (-34:ℤ) := by decide +kernel
private theorem lpChunk35_56_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 46 = (-5:ℤ) := by decide +kernel
private theorem lpChunk35_56_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 48 = (-46:ℤ) := by decide +kernel
private theorem lpChunk35_56_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 50 = (-14:ℤ) := by decide +kernel
private theorem lpChunk35_56_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 52 = (-28:ℤ) := by decide +kernel
private theorem lpChunk35_56_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 54 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_56_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 56 = (-58:ℤ) := by decide +kernel
private theorem lpChunk35_56_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 58 = (-13:ℤ) := by decide +kernel
private theorem lpChunk35_56_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 60 = (-27:ℤ) := by decide +kernel
private theorem lpChunk35_56_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_56_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 62 = (-2:ℤ) := by decide +kernel
private theorem lpChunk35_56_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 63 = (-2:ℤ) := by decide +kernel
private theorem lpAll35_56 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_56 j.val = lpChunkClaim35_56[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_56_0
  · exact lpChunk35_56_1
  · exact lpChunk35_56_2
  · exact lpChunk35_56_3
  · exact lpChunk35_56_4
  · exact lpChunk35_56_5
  · exact lpChunk35_56_6
  · exact lpChunk35_56_7
  · exact lpChunk35_56_8
  · exact lpChunk35_56_9
  · exact lpChunk35_56_10
  · exact lpChunk35_56_11
  · exact lpChunk35_56_12
  · exact lpChunk35_56_13
  · exact lpChunk35_56_14
  · exact lpChunk35_56_15
  · exact lpChunk35_56_16
  · exact lpChunk35_56_17
  · exact lpChunk35_56_18
  · exact lpChunk35_56_19
  · exact lpChunk35_56_20
  · exact lpChunk35_56_21
  · exact lpChunk35_56_22
  · exact lpChunk35_56_23
  · exact lpChunk35_56_24
  · exact lpChunk35_56_25
  · exact lpChunk35_56_26
  · exact lpChunk35_56_27
  · exact lpChunk35_56_28
  · exact lpChunk35_56_29
  · exact lpChunk35_56_30
  · exact lpChunk35_56_31
  · exact lpChunk35_56_32
  · exact lpChunk35_56_33
  · exact lpChunk35_56_34
  · exact lpChunk35_56_35
  · exact lpChunk35_56_36
  · exact lpChunk35_56_37
  · exact lpChunk35_56_38
  · exact lpChunk35_56_39
  · exact lpChunk35_56_40
  · exact lpChunk35_56_41
  · exact lpChunk35_56_42
  · exact lpChunk35_56_43
  · exact lpChunk35_56_44
  · exact lpChunk35_56_45
  · exact lpChunk35_56_46
  · exact lpChunk35_56_47
  · exact lpChunk35_56_48
  · exact lpChunk35_56_49
  · exact lpChunk35_56_50
  · exact lpChunk35_56_51
  · exact lpChunk35_56_52
  · exact lpChunk35_56_53
  · exact lpChunk35_56_54
  · exact lpChunk35_56_55
  · exact lpChunk35_56_56
  · exact lpChunk35_56_57
  · exact lpChunk35_56_58
  · exact lpChunk35_56_59
  · exact lpChunk35_56_60
  · exact lpChunk35_56_61
  · exact lpChunk35_56_62
  · exact lpChunk35_56_63
def lpNode35_56 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_56 := .leaf lpCombo35_56
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_56 lpCombo35_56 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_56[j]!)
    (by decide +kernel) lpAll35_56 (by decide +kernel))

#print axioms lpNode35_56

end UnionClosedBoundary.FiniteMask
