import CardinalityTenOrbitCert3Data
import CardinalityTenOrbitCert3Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim3_7 : List ℤ := [0, -5, -4, -19, -4, -18, -17, -33, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -4, -1, -4, -4, -5, 0, 0, 0, 0, 0, 0, 0, 0, -15, -32, -32, -55, -33, -54, -54, -68, 0, 0, 0, 0, 0, 0, 0, 0, -7, -12, -12, -17, -12, -11, -14, -10, -9, -13, -13, -13, -13, -13, -13, -11]
private theorem lpChunk3_7_0 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_7_1 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 1 = (-5:ℤ) := by decide +kernel
private theorem lpChunk3_7_2 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 2 = (-4:ℤ) := by decide +kernel
private theorem lpChunk3_7_3 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 3 = (-19:ℤ) := by decide +kernel
private theorem lpChunk3_7_4 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 4 = (-4:ℤ) := by decide +kernel
private theorem lpChunk3_7_5 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 5 = (-18:ℤ) := by decide +kernel
private theorem lpChunk3_7_6 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 6 = (-17:ℤ) := by decide +kernel
private theorem lpChunk3_7_7 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 7 = (-33:ℤ) := by decide +kernel
private theorem lpChunk3_7_8 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_7_9 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_7_10 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_7_11 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_7_12 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_7_13 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_7_14 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_7_15 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_7_16 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_7_17 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 17 = (-1:ℤ) := by decide +kernel
private theorem lpChunk3_7_18 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 18 = (-1:ℤ) := by decide +kernel
private theorem lpChunk3_7_19 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 19 = (-4:ℤ) := by decide +kernel
private theorem lpChunk3_7_20 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 20 = (-1:ℤ) := by decide +kernel
private theorem lpChunk3_7_21 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 21 = (-4:ℤ) := by decide +kernel
private theorem lpChunk3_7_22 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 22 = (-4:ℤ) := by decide +kernel
private theorem lpChunk3_7_23 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 23 = (-5:ℤ) := by decide +kernel
private theorem lpChunk3_7_24 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_7_25 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_7_26 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_7_27 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_7_28 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_7_29 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_7_30 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_7_31 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_7_32 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 32 = (-15:ℤ) := by decide +kernel
private theorem lpChunk3_7_33 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 33 = (-32:ℤ) := by decide +kernel
private theorem lpChunk3_7_34 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 34 = (-32:ℤ) := by decide +kernel
private theorem lpChunk3_7_35 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 35 = (-55:ℤ) := by decide +kernel
private theorem lpChunk3_7_36 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 36 = (-33:ℤ) := by decide +kernel
private theorem lpChunk3_7_37 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 37 = (-54:ℤ) := by decide +kernel
private theorem lpChunk3_7_38 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 38 = (-54:ℤ) := by decide +kernel
private theorem lpChunk3_7_39 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 39 = (-68:ℤ) := by decide +kernel
private theorem lpChunk3_7_40 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_7_41 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_7_42 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_7_43 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_7_44 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_7_45 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_7_46 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_7_47 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_7_48 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 48 = (-7:ℤ) := by decide +kernel
private theorem lpChunk3_7_49 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 49 = (-12:ℤ) := by decide +kernel
private theorem lpChunk3_7_50 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 50 = (-12:ℤ) := by decide +kernel
private theorem lpChunk3_7_51 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 51 = (-17:ℤ) := by decide +kernel
private theorem lpChunk3_7_52 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 52 = (-12:ℤ) := by decide +kernel
private theorem lpChunk3_7_53 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 53 = (-11:ℤ) := by decide +kernel
private theorem lpChunk3_7_54 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 54 = (-14:ℤ) := by decide +kernel
private theorem lpChunk3_7_55 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 55 = (-10:ℤ) := by decide +kernel
private theorem lpChunk3_7_56 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 56 = (-9:ℤ) := by decide +kernel
private theorem lpChunk3_7_57 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 57 = (-13:ℤ) := by decide +kernel
private theorem lpChunk3_7_58 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 58 = (-13:ℤ) := by decide +kernel
private theorem lpChunk3_7_59 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 59 = (-13:ℤ) := by decide +kernel
private theorem lpChunk3_7_60 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 60 = (-13:ℤ) := by decide +kernel
private theorem lpChunk3_7_61 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 61 = (-13:ℤ) := by decide +kernel
private theorem lpChunk3_7_62 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 62 = (-13:ℤ) := by decide +kernel
private theorem lpChunk3_7_63 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 63 = (-11:ℤ) := by decide +kernel
private theorem lpAll3_7 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_7 j.val = lpChunkClaim3_7[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk3_7_0
  · exact lpChunk3_7_1
  · exact lpChunk3_7_2
  · exact lpChunk3_7_3
  · exact lpChunk3_7_4
  · exact lpChunk3_7_5
  · exact lpChunk3_7_6
  · exact lpChunk3_7_7
  · exact lpChunk3_7_8
  · exact lpChunk3_7_9
  · exact lpChunk3_7_10
  · exact lpChunk3_7_11
  · exact lpChunk3_7_12
  · exact lpChunk3_7_13
  · exact lpChunk3_7_14
  · exact lpChunk3_7_15
  · exact lpChunk3_7_16
  · exact lpChunk3_7_17
  · exact lpChunk3_7_18
  · exact lpChunk3_7_19
  · exact lpChunk3_7_20
  · exact lpChunk3_7_21
  · exact lpChunk3_7_22
  · exact lpChunk3_7_23
  · exact lpChunk3_7_24
  · exact lpChunk3_7_25
  · exact lpChunk3_7_26
  · exact lpChunk3_7_27
  · exact lpChunk3_7_28
  · exact lpChunk3_7_29
  · exact lpChunk3_7_30
  · exact lpChunk3_7_31
  · exact lpChunk3_7_32
  · exact lpChunk3_7_33
  · exact lpChunk3_7_34
  · exact lpChunk3_7_35
  · exact lpChunk3_7_36
  · exact lpChunk3_7_37
  · exact lpChunk3_7_38
  · exact lpChunk3_7_39
  · exact lpChunk3_7_40
  · exact lpChunk3_7_41
  · exact lpChunk3_7_42
  · exact lpChunk3_7_43
  · exact lpChunk3_7_44
  · exact lpChunk3_7_45
  · exact lpChunk3_7_46
  · exact lpChunk3_7_47
  · exact lpChunk3_7_48
  · exact lpChunk3_7_49
  · exact lpChunk3_7_50
  · exact lpChunk3_7_51
  · exact lpChunk3_7_52
  · exact lpChunk3_7_53
  · exact lpChunk3_7_54
  · exact lpChunk3_7_55
  · exact lpChunk3_7_56
  · exact lpChunk3_7_57
  · exact lpChunk3_7_58
  · exact lpChunk3_7_59
  · exact lpChunk3_7_60
  · exact lpChunk3_7_61
  · exact lpChunk3_7_62
  · exact lpChunk3_7_63
def lpNode3_7 : ShapeUnsat 10 tenOrbitShape3 lpAssume3_7 := .leaf lpCombo3_7
  (lpPass_from_cached_chunks tenOrbitShape3 (shapeKnown 10 tenOrbitShape3) lpAssume3_7 lpCombo3_7 tenOrbitSlotMask3 tenOrbitSlotMask3_checked (fun j => lpChunkClaim3_7[j]!)
    (by decide +kernel) lpAll3_7 (by decide +kernel))

#print axioms lpNode3_7

end UnionClosedBoundary.FiniteMask
