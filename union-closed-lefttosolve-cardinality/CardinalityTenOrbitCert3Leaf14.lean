import CardinalityTenOrbitCert3Data
import CardinalityTenOrbitCert3Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim3_14 : List ℤ := [-11, -35, -34, -54, -33, -53, -57, -71, 0, 0, 0, 0, 0, 0, 0, 0, -10, -21, -16, -22, -17, -22, -22, -24, 0, 0, 0, 0, 0, 0, 0, 0, -10, -24, -20, -23, -18, -24, -22, -25, 0, 0, 0, 0, 0, 0, 0, 0, -2, -3, -3, -1, -3, -2, -2, -2, -5, -4, -4, -2, -3, -2, -3, -1]
private theorem lpChunk3_14_0 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 0 = (-11:ℤ) := by decide +kernel
private theorem lpChunk3_14_1 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 1 = (-35:ℤ) := by decide +kernel
private theorem lpChunk3_14_2 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 2 = (-34:ℤ) := by decide +kernel
private theorem lpChunk3_14_3 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 3 = (-54:ℤ) := by decide +kernel
private theorem lpChunk3_14_4 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 4 = (-33:ℤ) := by decide +kernel
private theorem lpChunk3_14_5 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 5 = (-53:ℤ) := by decide +kernel
private theorem lpChunk3_14_6 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 6 = (-57:ℤ) := by decide +kernel
private theorem lpChunk3_14_7 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 7 = (-71:ℤ) := by decide +kernel
private theorem lpChunk3_14_8 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_14_9 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_14_10 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_14_11 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_14_12 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_14_13 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_14_14 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_14_15 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_14_16 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 16 = (-10:ℤ) := by decide +kernel
private theorem lpChunk3_14_17 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 17 = (-21:ℤ) := by decide +kernel
private theorem lpChunk3_14_18 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 18 = (-16:ℤ) := by decide +kernel
private theorem lpChunk3_14_19 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 19 = (-22:ℤ) := by decide +kernel
private theorem lpChunk3_14_20 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 20 = (-17:ℤ) := by decide +kernel
private theorem lpChunk3_14_21 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 21 = (-22:ℤ) := by decide +kernel
private theorem lpChunk3_14_22 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 22 = (-22:ℤ) := by decide +kernel
private theorem lpChunk3_14_23 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 23 = (-24:ℤ) := by decide +kernel
private theorem lpChunk3_14_24 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_14_25 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_14_26 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_14_27 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_14_28 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_14_29 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_14_30 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_14_31 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_14_32 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 32 = (-10:ℤ) := by decide +kernel
private theorem lpChunk3_14_33 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 33 = (-24:ℤ) := by decide +kernel
private theorem lpChunk3_14_34 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 34 = (-20:ℤ) := by decide +kernel
private theorem lpChunk3_14_35 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 35 = (-23:ℤ) := by decide +kernel
private theorem lpChunk3_14_36 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 36 = (-18:ℤ) := by decide +kernel
private theorem lpChunk3_14_37 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 37 = (-24:ℤ) := by decide +kernel
private theorem lpChunk3_14_38 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 38 = (-22:ℤ) := by decide +kernel
private theorem lpChunk3_14_39 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 39 = (-25:ℤ) := by decide +kernel
private theorem lpChunk3_14_40 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_14_41 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_14_42 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_14_43 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_14_44 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_14_45 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_14_46 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_14_47 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_14_48 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 48 = (-2:ℤ) := by decide +kernel
private theorem lpChunk3_14_49 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 49 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_14_50 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 50 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_14_51 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 51 = (-1:ℤ) := by decide +kernel
private theorem lpChunk3_14_52 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 52 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_14_53 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 53 = (-2:ℤ) := by decide +kernel
private theorem lpChunk3_14_54 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 54 = (-2:ℤ) := by decide +kernel
private theorem lpChunk3_14_55 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 55 = (-2:ℤ) := by decide +kernel
private theorem lpChunk3_14_56 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 56 = (-5:ℤ) := by decide +kernel
private theorem lpChunk3_14_57 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 57 = (-4:ℤ) := by decide +kernel
private theorem lpChunk3_14_58 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 58 = (-4:ℤ) := by decide +kernel
private theorem lpChunk3_14_59 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 59 = (-2:ℤ) := by decide +kernel
private theorem lpChunk3_14_60 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 60 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_14_61 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 61 = (-2:ℤ) := by decide +kernel
private theorem lpChunk3_14_62 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 62 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_14_63 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 63 = (-1:ℤ) := by decide +kernel
private theorem lpAll3_14 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_14 j.val = lpChunkClaim3_14[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk3_14_0
  · exact lpChunk3_14_1
  · exact lpChunk3_14_2
  · exact lpChunk3_14_3
  · exact lpChunk3_14_4
  · exact lpChunk3_14_5
  · exact lpChunk3_14_6
  · exact lpChunk3_14_7
  · exact lpChunk3_14_8
  · exact lpChunk3_14_9
  · exact lpChunk3_14_10
  · exact lpChunk3_14_11
  · exact lpChunk3_14_12
  · exact lpChunk3_14_13
  · exact lpChunk3_14_14
  · exact lpChunk3_14_15
  · exact lpChunk3_14_16
  · exact lpChunk3_14_17
  · exact lpChunk3_14_18
  · exact lpChunk3_14_19
  · exact lpChunk3_14_20
  · exact lpChunk3_14_21
  · exact lpChunk3_14_22
  · exact lpChunk3_14_23
  · exact lpChunk3_14_24
  · exact lpChunk3_14_25
  · exact lpChunk3_14_26
  · exact lpChunk3_14_27
  · exact lpChunk3_14_28
  · exact lpChunk3_14_29
  · exact lpChunk3_14_30
  · exact lpChunk3_14_31
  · exact lpChunk3_14_32
  · exact lpChunk3_14_33
  · exact lpChunk3_14_34
  · exact lpChunk3_14_35
  · exact lpChunk3_14_36
  · exact lpChunk3_14_37
  · exact lpChunk3_14_38
  · exact lpChunk3_14_39
  · exact lpChunk3_14_40
  · exact lpChunk3_14_41
  · exact lpChunk3_14_42
  · exact lpChunk3_14_43
  · exact lpChunk3_14_44
  · exact lpChunk3_14_45
  · exact lpChunk3_14_46
  · exact lpChunk3_14_47
  · exact lpChunk3_14_48
  · exact lpChunk3_14_49
  · exact lpChunk3_14_50
  · exact lpChunk3_14_51
  · exact lpChunk3_14_52
  · exact lpChunk3_14_53
  · exact lpChunk3_14_54
  · exact lpChunk3_14_55
  · exact lpChunk3_14_56
  · exact lpChunk3_14_57
  · exact lpChunk3_14_58
  · exact lpChunk3_14_59
  · exact lpChunk3_14_60
  · exact lpChunk3_14_61
  · exact lpChunk3_14_62
  · exact lpChunk3_14_63
def lpNode3_14 : ShapeUnsat 10 tenOrbitShape3 lpAssume3_14 := .leaf lpCombo3_14
  (lpPass_from_cached_chunks tenOrbitShape3 (shapeKnown 10 tenOrbitShape3) lpAssume3_14 lpCombo3_14 tenOrbitSlotMask3 tenOrbitSlotMask3_checked (fun j => lpChunkClaim3_14[j]!)
    (by decide +kernel) lpAll3_14 (by decide +kernel))

#print axioms lpNode3_14

end UnionClosedBoundary.FiniteMask
