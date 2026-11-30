import CardinalityTenOrbitCert3Data
import CardinalityTenOrbitCert3Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim3_10 : List ℤ := [-16, -53, -11, -40, -10, -39, -1, -10, 0, 0, 0, 0, 0, 0, 0, 0, -39, -63, -25, -34, -26, -33, -3, -11, 0, 0, 0, 0, 0, 0, 0, 0, -5, -21, 0, -3, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -14, -32, -1, -4, -1, -4, 0, 0, -15, -31, -1, -4, -1, -5, 0, 0]
private theorem lpChunk3_10_0 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 0 = (-16:ℤ) := by decide +kernel
private theorem lpChunk3_10_1 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 1 = (-53:ℤ) := by decide +kernel
private theorem lpChunk3_10_2 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 2 = (-11:ℤ) := by decide +kernel
private theorem lpChunk3_10_3 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 3 = (-40:ℤ) := by decide +kernel
private theorem lpChunk3_10_4 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 4 = (-10:ℤ) := by decide +kernel
private theorem lpChunk3_10_5 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 5 = (-39:ℤ) := by decide +kernel
private theorem lpChunk3_10_6 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 6 = (-1:ℤ) := by decide +kernel
private theorem lpChunk3_10_7 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 7 = (-10:ℤ) := by decide +kernel
private theorem lpChunk3_10_8 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_9 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_10 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_11 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_12 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_13 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_14 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_15 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_16 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 16 = (-39:ℤ) := by decide +kernel
private theorem lpChunk3_10_17 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 17 = (-63:ℤ) := by decide +kernel
private theorem lpChunk3_10_18 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 18 = (-25:ℤ) := by decide +kernel
private theorem lpChunk3_10_19 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 19 = (-34:ℤ) := by decide +kernel
private theorem lpChunk3_10_20 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 20 = (-26:ℤ) := by decide +kernel
private theorem lpChunk3_10_21 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 21 = (-33:ℤ) := by decide +kernel
private theorem lpChunk3_10_22 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 22 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_10_23 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 23 = (-11:ℤ) := by decide +kernel
private theorem lpChunk3_10_24 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_25 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_26 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_27 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_28 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_29 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_30 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_31 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_32 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 32 = (-5:ℤ) := by decide +kernel
private theorem lpChunk3_10_33 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 33 = (-21:ℤ) := by decide +kernel
private theorem lpChunk3_10_34 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_35 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 35 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_10_36 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_37 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 37 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_10_38 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_39 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_40 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_41 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_42 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_43 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_44 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_45 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_46 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_47 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_48 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 48 = (-14:ℤ) := by decide +kernel
private theorem lpChunk3_10_49 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 49 = (-32:ℤ) := by decide +kernel
private theorem lpChunk3_10_50 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 50 = (-1:ℤ) := by decide +kernel
private theorem lpChunk3_10_51 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 51 = (-4:ℤ) := by decide +kernel
private theorem lpChunk3_10_52 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 52 = (-1:ℤ) := by decide +kernel
private theorem lpChunk3_10_53 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 53 = (-4:ℤ) := by decide +kernel
private theorem lpChunk3_10_54 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_55 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_56 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 56 = (-15:ℤ) := by decide +kernel
private theorem lpChunk3_10_57 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 57 = (-31:ℤ) := by decide +kernel
private theorem lpChunk3_10_58 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 58 = (-1:ℤ) := by decide +kernel
private theorem lpChunk3_10_59 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 59 = (-4:ℤ) := by decide +kernel
private theorem lpChunk3_10_60 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 60 = (-1:ℤ) := by decide +kernel
private theorem lpChunk3_10_61 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 61 = (-5:ℤ) := by decide +kernel
private theorem lpChunk3_10_62 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_10_63 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 63 = (0:ℤ) := by decide +kernel
private theorem lpAll3_10 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_10 j.val = lpChunkClaim3_10[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk3_10_0
  · exact lpChunk3_10_1
  · exact lpChunk3_10_2
  · exact lpChunk3_10_3
  · exact lpChunk3_10_4
  · exact lpChunk3_10_5
  · exact lpChunk3_10_6
  · exact lpChunk3_10_7
  · exact lpChunk3_10_8
  · exact lpChunk3_10_9
  · exact lpChunk3_10_10
  · exact lpChunk3_10_11
  · exact lpChunk3_10_12
  · exact lpChunk3_10_13
  · exact lpChunk3_10_14
  · exact lpChunk3_10_15
  · exact lpChunk3_10_16
  · exact lpChunk3_10_17
  · exact lpChunk3_10_18
  · exact lpChunk3_10_19
  · exact lpChunk3_10_20
  · exact lpChunk3_10_21
  · exact lpChunk3_10_22
  · exact lpChunk3_10_23
  · exact lpChunk3_10_24
  · exact lpChunk3_10_25
  · exact lpChunk3_10_26
  · exact lpChunk3_10_27
  · exact lpChunk3_10_28
  · exact lpChunk3_10_29
  · exact lpChunk3_10_30
  · exact lpChunk3_10_31
  · exact lpChunk3_10_32
  · exact lpChunk3_10_33
  · exact lpChunk3_10_34
  · exact lpChunk3_10_35
  · exact lpChunk3_10_36
  · exact lpChunk3_10_37
  · exact lpChunk3_10_38
  · exact lpChunk3_10_39
  · exact lpChunk3_10_40
  · exact lpChunk3_10_41
  · exact lpChunk3_10_42
  · exact lpChunk3_10_43
  · exact lpChunk3_10_44
  · exact lpChunk3_10_45
  · exact lpChunk3_10_46
  · exact lpChunk3_10_47
  · exact lpChunk3_10_48
  · exact lpChunk3_10_49
  · exact lpChunk3_10_50
  · exact lpChunk3_10_51
  · exact lpChunk3_10_52
  · exact lpChunk3_10_53
  · exact lpChunk3_10_54
  · exact lpChunk3_10_55
  · exact lpChunk3_10_56
  · exact lpChunk3_10_57
  · exact lpChunk3_10_58
  · exact lpChunk3_10_59
  · exact lpChunk3_10_60
  · exact lpChunk3_10_61
  · exact lpChunk3_10_62
  · exact lpChunk3_10_63
def lpNode3_10 : ShapeUnsat 10 tenOrbitShape3 lpAssume3_10 := .leaf lpCombo3_10
  (lpPass_from_cached_chunks tenOrbitShape3 (shapeKnown 10 tenOrbitShape3) lpAssume3_10 lpCombo3_10 tenOrbitSlotMask3 tenOrbitSlotMask3_checked (fun j => lpChunkClaim3_10[j]!)
    (by decide +kernel) lpAll3_10 (by decide +kernel))

#print axioms lpNode3_10

end UnionClosedBoundary.FiniteMask
