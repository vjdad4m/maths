import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_61 : List ℤ := [-12, 0, -26, 0, -13, 0, -26, 0, -15, 0, -25, 0, -3, 0, -10, 0, -7, 0, -13, 0, -1, 0, -5, 0, -1, 0, -6, 0, -3, 0, -8, 0, -40, 0, -65, 0, -41, 0, -60, 0, -41, 0, -60, 0, -20, 0, -33, 0, -26, 0, -40, 0, -1, 0, -20, 0, -6, 0, -20, 0, -7, 0, -19, -23]
private theorem lpChunk35_61_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 0 = (-12:ℤ) := by decide +kernel
private theorem lpChunk35_61_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 2 = (-26:ℤ) := by decide +kernel
private theorem lpChunk35_61_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 4 = (-13:ℤ) := by decide +kernel
private theorem lpChunk35_61_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 6 = (-26:ℤ) := by decide +kernel
private theorem lpChunk35_61_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 8 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_61_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 10 = (-25:ℤ) := by decide +kernel
private theorem lpChunk35_61_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 12 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_61_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 14 = (-10:ℤ) := by decide +kernel
private theorem lpChunk35_61_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 16 = (-7:ℤ) := by decide +kernel
private theorem lpChunk35_61_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 18 = (-13:ℤ) := by decide +kernel
private theorem lpChunk35_61_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 20 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_61_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 22 = (-5:ℤ) := by decide +kernel
private theorem lpChunk35_61_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 24 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_61_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 26 = (-6:ℤ) := by decide +kernel
private theorem lpChunk35_61_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 28 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_61_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 30 = (-8:ℤ) := by decide +kernel
private theorem lpChunk35_61_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 32 = (-40:ℤ) := by decide +kernel
private theorem lpChunk35_61_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 34 = (-65:ℤ) := by decide +kernel
private theorem lpChunk35_61_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 36 = (-41:ℤ) := by decide +kernel
private theorem lpChunk35_61_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 38 = (-60:ℤ) := by decide +kernel
private theorem lpChunk35_61_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 40 = (-41:ℤ) := by decide +kernel
private theorem lpChunk35_61_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 42 = (-60:ℤ) := by decide +kernel
private theorem lpChunk35_61_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 44 = (-20:ℤ) := by decide +kernel
private theorem lpChunk35_61_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 46 = (-33:ℤ) := by decide +kernel
private theorem lpChunk35_61_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 48 = (-26:ℤ) := by decide +kernel
private theorem lpChunk35_61_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 50 = (-40:ℤ) := by decide +kernel
private theorem lpChunk35_61_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 52 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_61_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 54 = (-20:ℤ) := by decide +kernel
private theorem lpChunk35_61_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 56 = (-6:ℤ) := by decide +kernel
private theorem lpChunk35_61_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 58 = (-20:ℤ) := by decide +kernel
private theorem lpChunk35_61_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 60 = (-7:ℤ) := by decide +kernel
private theorem lpChunk35_61_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_61_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 62 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_61_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 63 = (-23:ℤ) := by decide +kernel
private theorem lpAll35_61 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_61 j.val = lpChunkClaim35_61[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_61_0
  · exact lpChunk35_61_1
  · exact lpChunk35_61_2
  · exact lpChunk35_61_3
  · exact lpChunk35_61_4
  · exact lpChunk35_61_5
  · exact lpChunk35_61_6
  · exact lpChunk35_61_7
  · exact lpChunk35_61_8
  · exact lpChunk35_61_9
  · exact lpChunk35_61_10
  · exact lpChunk35_61_11
  · exact lpChunk35_61_12
  · exact lpChunk35_61_13
  · exact lpChunk35_61_14
  · exact lpChunk35_61_15
  · exact lpChunk35_61_16
  · exact lpChunk35_61_17
  · exact lpChunk35_61_18
  · exact lpChunk35_61_19
  · exact lpChunk35_61_20
  · exact lpChunk35_61_21
  · exact lpChunk35_61_22
  · exact lpChunk35_61_23
  · exact lpChunk35_61_24
  · exact lpChunk35_61_25
  · exact lpChunk35_61_26
  · exact lpChunk35_61_27
  · exact lpChunk35_61_28
  · exact lpChunk35_61_29
  · exact lpChunk35_61_30
  · exact lpChunk35_61_31
  · exact lpChunk35_61_32
  · exact lpChunk35_61_33
  · exact lpChunk35_61_34
  · exact lpChunk35_61_35
  · exact lpChunk35_61_36
  · exact lpChunk35_61_37
  · exact lpChunk35_61_38
  · exact lpChunk35_61_39
  · exact lpChunk35_61_40
  · exact lpChunk35_61_41
  · exact lpChunk35_61_42
  · exact lpChunk35_61_43
  · exact lpChunk35_61_44
  · exact lpChunk35_61_45
  · exact lpChunk35_61_46
  · exact lpChunk35_61_47
  · exact lpChunk35_61_48
  · exact lpChunk35_61_49
  · exact lpChunk35_61_50
  · exact lpChunk35_61_51
  · exact lpChunk35_61_52
  · exact lpChunk35_61_53
  · exact lpChunk35_61_54
  · exact lpChunk35_61_55
  · exact lpChunk35_61_56
  · exact lpChunk35_61_57
  · exact lpChunk35_61_58
  · exact lpChunk35_61_59
  · exact lpChunk35_61_60
  · exact lpChunk35_61_61
  · exact lpChunk35_61_62
  · exact lpChunk35_61_63
def lpNode35_61 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_61 := .leaf lpCombo35_61
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_61 lpCombo35_61 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_61[j]!)
    (by decide +kernel) lpAll35_61 (by decide +kernel))

#print axioms lpNode35_61

end UnionClosedBoundary.FiniteMask
