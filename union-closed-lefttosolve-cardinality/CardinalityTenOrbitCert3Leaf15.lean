import CardinalityTenOrbitCert3Data
import CardinalityTenOrbitCert3Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim3_15 : List ℤ := [-21, -41, -22, -24, -21, -21, -10, -3, 0, 0, 0, 0, 0, 0, 0, 0, -44, -71, -43, -31, -43, -31, -13, -4, 0, 0, 0, 0, 0, 0, 0, 0, -23, -22, -10, -3, -9, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -42, -21, -14, -3, -14, -3, 0, 0, -49, -18, -15, -3, -14, -3, 0, 0]
private theorem lpChunk3_15_0 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 0 = (-21:ℤ) := by decide +kernel
private theorem lpChunk3_15_1 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 1 = (-41:ℤ) := by decide +kernel
private theorem lpChunk3_15_2 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 2 = (-22:ℤ) := by decide +kernel
private theorem lpChunk3_15_3 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 3 = (-24:ℤ) := by decide +kernel
private theorem lpChunk3_15_4 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 4 = (-21:ℤ) := by decide +kernel
private theorem lpChunk3_15_5 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 5 = (-21:ℤ) := by decide +kernel
private theorem lpChunk3_15_6 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 6 = (-10:ℤ) := by decide +kernel
private theorem lpChunk3_15_7 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 7 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_15_8 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_9 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_10 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_11 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_12 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_13 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_14 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_15 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_16 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 16 = (-44:ℤ) := by decide +kernel
private theorem lpChunk3_15_17 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 17 = (-71:ℤ) := by decide +kernel
private theorem lpChunk3_15_18 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 18 = (-43:ℤ) := by decide +kernel
private theorem lpChunk3_15_19 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 19 = (-31:ℤ) := by decide +kernel
private theorem lpChunk3_15_20 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 20 = (-43:ℤ) := by decide +kernel
private theorem lpChunk3_15_21 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 21 = (-31:ℤ) := by decide +kernel
private theorem lpChunk3_15_22 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 22 = (-13:ℤ) := by decide +kernel
private theorem lpChunk3_15_23 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 23 = (-4:ℤ) := by decide +kernel
private theorem lpChunk3_15_24 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_25 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_26 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_27 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_28 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_29 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_30 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_31 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_32 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 32 = (-23:ℤ) := by decide +kernel
private theorem lpChunk3_15_33 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 33 = (-22:ℤ) := by decide +kernel
private theorem lpChunk3_15_34 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 34 = (-10:ℤ) := by decide +kernel
private theorem lpChunk3_15_35 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 35 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_15_36 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 36 = (-9:ℤ) := by decide +kernel
private theorem lpChunk3_15_37 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 37 = (-4:ℤ) := by decide +kernel
private theorem lpChunk3_15_38 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_39 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_40 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_41 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_42 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_43 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_44 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_45 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_46 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_47 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_48 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 48 = (-42:ℤ) := by decide +kernel
private theorem lpChunk3_15_49 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 49 = (-21:ℤ) := by decide +kernel
private theorem lpChunk3_15_50 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 50 = (-14:ℤ) := by decide +kernel
private theorem lpChunk3_15_51 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 51 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_15_52 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 52 = (-14:ℤ) := by decide +kernel
private theorem lpChunk3_15_53 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 53 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_15_54 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_55 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_56 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 56 = (-49:ℤ) := by decide +kernel
private theorem lpChunk3_15_57 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 57 = (-18:ℤ) := by decide +kernel
private theorem lpChunk3_15_58 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 58 = (-15:ℤ) := by decide +kernel
private theorem lpChunk3_15_59 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 59 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_15_60 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 60 = (-14:ℤ) := by decide +kernel
private theorem lpChunk3_15_61 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 61 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_15_62 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_15_63 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 63 = (0:ℤ) := by decide +kernel
private theorem lpAll3_15 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_15 j.val = lpChunkClaim3_15[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk3_15_0
  · exact lpChunk3_15_1
  · exact lpChunk3_15_2
  · exact lpChunk3_15_3
  · exact lpChunk3_15_4
  · exact lpChunk3_15_5
  · exact lpChunk3_15_6
  · exact lpChunk3_15_7
  · exact lpChunk3_15_8
  · exact lpChunk3_15_9
  · exact lpChunk3_15_10
  · exact lpChunk3_15_11
  · exact lpChunk3_15_12
  · exact lpChunk3_15_13
  · exact lpChunk3_15_14
  · exact lpChunk3_15_15
  · exact lpChunk3_15_16
  · exact lpChunk3_15_17
  · exact lpChunk3_15_18
  · exact lpChunk3_15_19
  · exact lpChunk3_15_20
  · exact lpChunk3_15_21
  · exact lpChunk3_15_22
  · exact lpChunk3_15_23
  · exact lpChunk3_15_24
  · exact lpChunk3_15_25
  · exact lpChunk3_15_26
  · exact lpChunk3_15_27
  · exact lpChunk3_15_28
  · exact lpChunk3_15_29
  · exact lpChunk3_15_30
  · exact lpChunk3_15_31
  · exact lpChunk3_15_32
  · exact lpChunk3_15_33
  · exact lpChunk3_15_34
  · exact lpChunk3_15_35
  · exact lpChunk3_15_36
  · exact lpChunk3_15_37
  · exact lpChunk3_15_38
  · exact lpChunk3_15_39
  · exact lpChunk3_15_40
  · exact lpChunk3_15_41
  · exact lpChunk3_15_42
  · exact lpChunk3_15_43
  · exact lpChunk3_15_44
  · exact lpChunk3_15_45
  · exact lpChunk3_15_46
  · exact lpChunk3_15_47
  · exact lpChunk3_15_48
  · exact lpChunk3_15_49
  · exact lpChunk3_15_50
  · exact lpChunk3_15_51
  · exact lpChunk3_15_52
  · exact lpChunk3_15_53
  · exact lpChunk3_15_54
  · exact lpChunk3_15_55
  · exact lpChunk3_15_56
  · exact lpChunk3_15_57
  · exact lpChunk3_15_58
  · exact lpChunk3_15_59
  · exact lpChunk3_15_60
  · exact lpChunk3_15_61
  · exact lpChunk3_15_62
  · exact lpChunk3_15_63
def lpNode3_15 : ShapeUnsat 10 tenOrbitShape3 lpAssume3_15 := .leaf lpCombo3_15
  (lpPass_from_cached_chunks tenOrbitShape3 (shapeKnown 10 tenOrbitShape3) lpAssume3_15 lpCombo3_15 tenOrbitSlotMask3 tenOrbitSlotMask3_checked (fun j => lpChunkClaim3_15[j]!)
    (by decide +kernel) lpAll3_15 (by decide +kernel))

#print axioms lpNode3_15

end UnionClosedBoundary.FiniteMask
