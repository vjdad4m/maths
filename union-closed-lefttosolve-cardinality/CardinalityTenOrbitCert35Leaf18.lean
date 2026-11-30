import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_18 : List ℤ := [-7, 0, -40, 0, -9, 0, -26, 0, -9, 0, -25, 0, -8, 0, -35, 0, -15, 0, -53, 0, -10, 0, -33, 0, -10, 0, -33, 0, -4, 0, -33, 0, 0, 0, -10, 0, 0, 0, -4, 0, 0, 0, -4, 0, 0, 0, -5, 0, 0, 0, -17, 0, 0, 0, -5, 0, 0, 0, -8, 0, 0, 0, -6, -14]
private theorem lpChunk35_18_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 0 = (-7:ℤ) := by decide +kernel
private theorem lpChunk35_18_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 2 = (-40:ℤ) := by decide +kernel
private theorem lpChunk35_18_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 4 = (-9:ℤ) := by decide +kernel
private theorem lpChunk35_18_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 6 = (-26:ℤ) := by decide +kernel
private theorem lpChunk35_18_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 8 = (-9:ℤ) := by decide +kernel
private theorem lpChunk35_18_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 10 = (-25:ℤ) := by decide +kernel
private theorem lpChunk35_18_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 12 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_18_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 14 = (-35:ℤ) := by decide +kernel
private theorem lpChunk35_18_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 16 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_18_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 18 = (-53:ℤ) := by decide +kernel
private theorem lpChunk35_18_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 20 = (-10:ℤ) := by decide +kernel
private theorem lpChunk35_18_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 22 = (-33:ℤ) := by decide +kernel
private theorem lpChunk35_18_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 24 = (-10:ℤ) := by decide +kernel
private theorem lpChunk35_18_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 26 = (-33:ℤ) := by decide +kernel
private theorem lpChunk35_18_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 28 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_18_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 30 = (-33:ℤ) := by decide +kernel
private theorem lpChunk35_18_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 34 = (-10:ℤ) := by decide +kernel
private theorem lpChunk35_18_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 38 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_18_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 42 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_18_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 46 = (-5:ℤ) := by decide +kernel
private theorem lpChunk35_18_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 50 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_18_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 54 = (-5:ℤ) := by decide +kernel
private theorem lpChunk35_18_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 58 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_18_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_18_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 62 = (-6:ℤ) := by decide +kernel
private theorem lpChunk35_18_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 63 = (-14:ℤ) := by decide +kernel
private theorem lpAll35_18 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_18 j.val = lpChunkClaim35_18[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_18_0
  · exact lpChunk35_18_1
  · exact lpChunk35_18_2
  · exact lpChunk35_18_3
  · exact lpChunk35_18_4
  · exact lpChunk35_18_5
  · exact lpChunk35_18_6
  · exact lpChunk35_18_7
  · exact lpChunk35_18_8
  · exact lpChunk35_18_9
  · exact lpChunk35_18_10
  · exact lpChunk35_18_11
  · exact lpChunk35_18_12
  · exact lpChunk35_18_13
  · exact lpChunk35_18_14
  · exact lpChunk35_18_15
  · exact lpChunk35_18_16
  · exact lpChunk35_18_17
  · exact lpChunk35_18_18
  · exact lpChunk35_18_19
  · exact lpChunk35_18_20
  · exact lpChunk35_18_21
  · exact lpChunk35_18_22
  · exact lpChunk35_18_23
  · exact lpChunk35_18_24
  · exact lpChunk35_18_25
  · exact lpChunk35_18_26
  · exact lpChunk35_18_27
  · exact lpChunk35_18_28
  · exact lpChunk35_18_29
  · exact lpChunk35_18_30
  · exact lpChunk35_18_31
  · exact lpChunk35_18_32
  · exact lpChunk35_18_33
  · exact lpChunk35_18_34
  · exact lpChunk35_18_35
  · exact lpChunk35_18_36
  · exact lpChunk35_18_37
  · exact lpChunk35_18_38
  · exact lpChunk35_18_39
  · exact lpChunk35_18_40
  · exact lpChunk35_18_41
  · exact lpChunk35_18_42
  · exact lpChunk35_18_43
  · exact lpChunk35_18_44
  · exact lpChunk35_18_45
  · exact lpChunk35_18_46
  · exact lpChunk35_18_47
  · exact lpChunk35_18_48
  · exact lpChunk35_18_49
  · exact lpChunk35_18_50
  · exact lpChunk35_18_51
  · exact lpChunk35_18_52
  · exact lpChunk35_18_53
  · exact lpChunk35_18_54
  · exact lpChunk35_18_55
  · exact lpChunk35_18_56
  · exact lpChunk35_18_57
  · exact lpChunk35_18_58
  · exact lpChunk35_18_59
  · exact lpChunk35_18_60
  · exact lpChunk35_18_61
  · exact lpChunk35_18_62
  · exact lpChunk35_18_63
def lpNode35_18 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_18 := .leaf lpCombo35_18
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_18 lpCombo35_18 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_18[j]!)
    (by decide +kernel) lpAll35_18 (by decide +kernel))

#print axioms lpNode35_18

end UnionClosedBoundary.FiniteMask
