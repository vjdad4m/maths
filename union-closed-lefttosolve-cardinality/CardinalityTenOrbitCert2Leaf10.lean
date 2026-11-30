import CardinalityTenOrbitCert2Data
import CardinalityTenOrbitCert2Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim2_10 : List ℤ := [0, -16, -17, -96, 0, -2, -2, -47, -13, -91, -89, -202, -1, -40, -41, -147, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -3, -48, 0, 0, 0, -4, -2, -20, -19, -90, 0, 0, 0, -63]
private theorem lpChunk2_10_0 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_1 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 1 = (-16:ℤ) := by decide +kernel
private theorem lpChunk2_10_2 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 2 = (-17:ℤ) := by decide +kernel
private theorem lpChunk2_10_3 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 3 = (-96:ℤ) := by decide +kernel
private theorem lpChunk2_10_4 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_5 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 5 = (-2:ℤ) := by decide +kernel
private theorem lpChunk2_10_6 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 6 = (-2:ℤ) := by decide +kernel
private theorem lpChunk2_10_7 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 7 = (-47:ℤ) := by decide +kernel
private theorem lpChunk2_10_8 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 8 = (-13:ℤ) := by decide +kernel
private theorem lpChunk2_10_9 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 9 = (-91:ℤ) := by decide +kernel
private theorem lpChunk2_10_10 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 10 = (-89:ℤ) := by decide +kernel
private theorem lpChunk2_10_11 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 11 = (-202:ℤ) := by decide +kernel
private theorem lpChunk2_10_12 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 12 = (-1:ℤ) := by decide +kernel
private theorem lpChunk2_10_13 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 13 = (-40:ℤ) := by decide +kernel
private theorem lpChunk2_10_14 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 14 = (-41:ℤ) := by decide +kernel
private theorem lpChunk2_10_15 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 15 = (-147:ℤ) := by decide +kernel
private theorem lpChunk2_10_16 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_17 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_18 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_19 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_20 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_21 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_22 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_23 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_24 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_25 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_26 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_27 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_28 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_29 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_30 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_31 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_32 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_33 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_34 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_35 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_36 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_37 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_38 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_39 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_40 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_41 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_42 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_43 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_44 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_45 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_46 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_47 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_48 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_49 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 49 = (-2:ℤ) := by decide +kernel
private theorem lpChunk2_10_50 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 50 = (-3:ℤ) := by decide +kernel
private theorem lpChunk2_10_51 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 51 = (-48:ℤ) := by decide +kernel
private theorem lpChunk2_10_52 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_53 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_54 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_55 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 55 = (-4:ℤ) := by decide +kernel
private theorem lpChunk2_10_56 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 56 = (-2:ℤ) := by decide +kernel
private theorem lpChunk2_10_57 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 57 = (-20:ℤ) := by decide +kernel
private theorem lpChunk2_10_58 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 58 = (-19:ℤ) := by decide +kernel
private theorem lpChunk2_10_59 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 59 = (-90:ℤ) := by decide +kernel
private theorem lpChunk2_10_60 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_61 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_62 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk2_10_63 : lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 63 = (-63:ℤ) := by decide +kernel
private theorem lpAll2_10 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask2 lpCombo2_10 j.val = lpChunkClaim2_10[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk2_10_0
  · exact lpChunk2_10_1
  · exact lpChunk2_10_2
  · exact lpChunk2_10_3
  · exact lpChunk2_10_4
  · exact lpChunk2_10_5
  · exact lpChunk2_10_6
  · exact lpChunk2_10_7
  · exact lpChunk2_10_8
  · exact lpChunk2_10_9
  · exact lpChunk2_10_10
  · exact lpChunk2_10_11
  · exact lpChunk2_10_12
  · exact lpChunk2_10_13
  · exact lpChunk2_10_14
  · exact lpChunk2_10_15
  · exact lpChunk2_10_16
  · exact lpChunk2_10_17
  · exact lpChunk2_10_18
  · exact lpChunk2_10_19
  · exact lpChunk2_10_20
  · exact lpChunk2_10_21
  · exact lpChunk2_10_22
  · exact lpChunk2_10_23
  · exact lpChunk2_10_24
  · exact lpChunk2_10_25
  · exact lpChunk2_10_26
  · exact lpChunk2_10_27
  · exact lpChunk2_10_28
  · exact lpChunk2_10_29
  · exact lpChunk2_10_30
  · exact lpChunk2_10_31
  · exact lpChunk2_10_32
  · exact lpChunk2_10_33
  · exact lpChunk2_10_34
  · exact lpChunk2_10_35
  · exact lpChunk2_10_36
  · exact lpChunk2_10_37
  · exact lpChunk2_10_38
  · exact lpChunk2_10_39
  · exact lpChunk2_10_40
  · exact lpChunk2_10_41
  · exact lpChunk2_10_42
  · exact lpChunk2_10_43
  · exact lpChunk2_10_44
  · exact lpChunk2_10_45
  · exact lpChunk2_10_46
  · exact lpChunk2_10_47
  · exact lpChunk2_10_48
  · exact lpChunk2_10_49
  · exact lpChunk2_10_50
  · exact lpChunk2_10_51
  · exact lpChunk2_10_52
  · exact lpChunk2_10_53
  · exact lpChunk2_10_54
  · exact lpChunk2_10_55
  · exact lpChunk2_10_56
  · exact lpChunk2_10_57
  · exact lpChunk2_10_58
  · exact lpChunk2_10_59
  · exact lpChunk2_10_60
  · exact lpChunk2_10_61
  · exact lpChunk2_10_62
  · exact lpChunk2_10_63
def lpNode2_10 : ShapeUnsat 10 tenOrbitShape2 lpAssume2_10 := .leaf lpCombo2_10
  (lpPass_from_cached_chunks tenOrbitShape2 (shapeKnown 10 tenOrbitShape2) lpAssume2_10 lpCombo2_10 tenOrbitSlotMask2 tenOrbitSlotMask2_checked (fun j => lpChunkClaim2_10[j]!)
    (by decide +kernel) lpAll2_10 (by decide +kernel))

#print axioms lpNode2_10

end UnionClosedBoundary.FiniteMask
