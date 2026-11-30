import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_7 : List ℤ := [-32, 0, -40, 0, -40, 0, -20, 0, -40, 0, -20, 0, -20, 0, 0, 0, -44, 0, -20, 0, -20, 0, -1, 0, -20, 0, 0, 0, -1, 0, 0, 0, -40, 0, -20, 0, -20, 0, -1, 0, -20, 0, 0, 0, 0, 0, 0, 0, -20, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private theorem lpChunk35_7_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 0 = (-32:ℤ) := by decide +kernel
private theorem lpChunk35_7_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 2 = (-40:ℤ) := by decide +kernel
private theorem lpChunk35_7_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 4 = (-40:ℤ) := by decide +kernel
private theorem lpChunk35_7_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 6 = (-20:ℤ) := by decide +kernel
private theorem lpChunk35_7_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 8 = (-40:ℤ) := by decide +kernel
private theorem lpChunk35_7_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 10 = (-20:ℤ) := by decide +kernel
private theorem lpChunk35_7_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 12 = (-20:ℤ) := by decide +kernel
private theorem lpChunk35_7_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 16 = (-44:ℤ) := by decide +kernel
private theorem lpChunk35_7_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 18 = (-20:ℤ) := by decide +kernel
private theorem lpChunk35_7_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 20 = (-20:ℤ) := by decide +kernel
private theorem lpChunk35_7_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 22 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_7_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 24 = (-20:ℤ) := by decide +kernel
private theorem lpChunk35_7_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 28 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_7_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 32 = (-40:ℤ) := by decide +kernel
private theorem lpChunk35_7_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 34 = (-20:ℤ) := by decide +kernel
private theorem lpChunk35_7_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 36 = (-20:ℤ) := by decide +kernel
private theorem lpChunk35_7_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 38 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_7_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 40 = (-20:ℤ) := by decide +kernel
private theorem lpChunk35_7_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 48 = (-20:ℤ) := by decide +kernel
private theorem lpChunk35_7_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 52 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_7_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_7_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 63 = (0:ℤ) := by decide +kernel
private theorem lpAll35_7 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_7 j.val = lpChunkClaim35_7[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_7_0
  · exact lpChunk35_7_1
  · exact lpChunk35_7_2
  · exact lpChunk35_7_3
  · exact lpChunk35_7_4
  · exact lpChunk35_7_5
  · exact lpChunk35_7_6
  · exact lpChunk35_7_7
  · exact lpChunk35_7_8
  · exact lpChunk35_7_9
  · exact lpChunk35_7_10
  · exact lpChunk35_7_11
  · exact lpChunk35_7_12
  · exact lpChunk35_7_13
  · exact lpChunk35_7_14
  · exact lpChunk35_7_15
  · exact lpChunk35_7_16
  · exact lpChunk35_7_17
  · exact lpChunk35_7_18
  · exact lpChunk35_7_19
  · exact lpChunk35_7_20
  · exact lpChunk35_7_21
  · exact lpChunk35_7_22
  · exact lpChunk35_7_23
  · exact lpChunk35_7_24
  · exact lpChunk35_7_25
  · exact lpChunk35_7_26
  · exact lpChunk35_7_27
  · exact lpChunk35_7_28
  · exact lpChunk35_7_29
  · exact lpChunk35_7_30
  · exact lpChunk35_7_31
  · exact lpChunk35_7_32
  · exact lpChunk35_7_33
  · exact lpChunk35_7_34
  · exact lpChunk35_7_35
  · exact lpChunk35_7_36
  · exact lpChunk35_7_37
  · exact lpChunk35_7_38
  · exact lpChunk35_7_39
  · exact lpChunk35_7_40
  · exact lpChunk35_7_41
  · exact lpChunk35_7_42
  · exact lpChunk35_7_43
  · exact lpChunk35_7_44
  · exact lpChunk35_7_45
  · exact lpChunk35_7_46
  · exact lpChunk35_7_47
  · exact lpChunk35_7_48
  · exact lpChunk35_7_49
  · exact lpChunk35_7_50
  · exact lpChunk35_7_51
  · exact lpChunk35_7_52
  · exact lpChunk35_7_53
  · exact lpChunk35_7_54
  · exact lpChunk35_7_55
  · exact lpChunk35_7_56
  · exact lpChunk35_7_57
  · exact lpChunk35_7_58
  · exact lpChunk35_7_59
  · exact lpChunk35_7_60
  · exact lpChunk35_7_61
  · exact lpChunk35_7_62
  · exact lpChunk35_7_63
def lpNode35_7 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_7 := .leaf lpCombo35_7
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_7 lpCombo35_7 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_7[j]!)
    (by decide +kernel) lpAll35_7 (by decide +kernel))

#print axioms lpNode35_7

end UnionClosedBoundary.FiniteMask
