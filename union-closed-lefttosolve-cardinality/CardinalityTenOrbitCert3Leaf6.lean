import CardinalityTenOrbitCert3Data
import CardinalityTenOrbitCert3Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim3_6 : List ℤ := [0, -2, -1, -4, -1, -4, -3, -10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -11, -10, -10, -12, -5, -6, -6, -32, -12, -11, -10, -28, -7, -25, -19, -81]
private theorem lpChunk3_6_0 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_1 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 1 = (-2:ℤ) := by decide +kernel
private theorem lpChunk3_6_2 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 2 = (-1:ℤ) := by decide +kernel
private theorem lpChunk3_6_3 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 3 = (-4:ℤ) := by decide +kernel
private theorem lpChunk3_6_4 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 4 = (-1:ℤ) := by decide +kernel
private theorem lpChunk3_6_5 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 5 = (-4:ℤ) := by decide +kernel
private theorem lpChunk3_6_6 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 6 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_6_7 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 7 = (-10:ℤ) := by decide +kernel
private theorem lpChunk3_6_8 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_9 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_10 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_11 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_12 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_13 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_14 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_15 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_16 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_17 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_18 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_19 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_20 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_21 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_22 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_23 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 23 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_6_24 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_25 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_26 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_27 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_28 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_29 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_30 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_31 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_32 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_33 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_34 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_35 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_36 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_37 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_38 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_39 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_40 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_41 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_42 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_43 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_44 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_45 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_46 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_47 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_6_48 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 48 = (-11:ℤ) := by decide +kernel
private theorem lpChunk3_6_49 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 49 = (-10:ℤ) := by decide +kernel
private theorem lpChunk3_6_50 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 50 = (-10:ℤ) := by decide +kernel
private theorem lpChunk3_6_51 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 51 = (-12:ℤ) := by decide +kernel
private theorem lpChunk3_6_52 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 52 = (-5:ℤ) := by decide +kernel
private theorem lpChunk3_6_53 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 53 = (-6:ℤ) := by decide +kernel
private theorem lpChunk3_6_54 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 54 = (-6:ℤ) := by decide +kernel
private theorem lpChunk3_6_55 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 55 = (-32:ℤ) := by decide +kernel
private theorem lpChunk3_6_56 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 56 = (-12:ℤ) := by decide +kernel
private theorem lpChunk3_6_57 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 57 = (-11:ℤ) := by decide +kernel
private theorem lpChunk3_6_58 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 58 = (-10:ℤ) := by decide +kernel
private theorem lpChunk3_6_59 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 59 = (-28:ℤ) := by decide +kernel
private theorem lpChunk3_6_60 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 60 = (-7:ℤ) := by decide +kernel
private theorem lpChunk3_6_61 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 61 = (-25:ℤ) := by decide +kernel
private theorem lpChunk3_6_62 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 62 = (-19:ℤ) := by decide +kernel
private theorem lpChunk3_6_63 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 63 = (-81:ℤ) := by decide +kernel
private theorem lpAll3_6 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_6 j.val = lpChunkClaim3_6[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk3_6_0
  · exact lpChunk3_6_1
  · exact lpChunk3_6_2
  · exact lpChunk3_6_3
  · exact lpChunk3_6_4
  · exact lpChunk3_6_5
  · exact lpChunk3_6_6
  · exact lpChunk3_6_7
  · exact lpChunk3_6_8
  · exact lpChunk3_6_9
  · exact lpChunk3_6_10
  · exact lpChunk3_6_11
  · exact lpChunk3_6_12
  · exact lpChunk3_6_13
  · exact lpChunk3_6_14
  · exact lpChunk3_6_15
  · exact lpChunk3_6_16
  · exact lpChunk3_6_17
  · exact lpChunk3_6_18
  · exact lpChunk3_6_19
  · exact lpChunk3_6_20
  · exact lpChunk3_6_21
  · exact lpChunk3_6_22
  · exact lpChunk3_6_23
  · exact lpChunk3_6_24
  · exact lpChunk3_6_25
  · exact lpChunk3_6_26
  · exact lpChunk3_6_27
  · exact lpChunk3_6_28
  · exact lpChunk3_6_29
  · exact lpChunk3_6_30
  · exact lpChunk3_6_31
  · exact lpChunk3_6_32
  · exact lpChunk3_6_33
  · exact lpChunk3_6_34
  · exact lpChunk3_6_35
  · exact lpChunk3_6_36
  · exact lpChunk3_6_37
  · exact lpChunk3_6_38
  · exact lpChunk3_6_39
  · exact lpChunk3_6_40
  · exact lpChunk3_6_41
  · exact lpChunk3_6_42
  · exact lpChunk3_6_43
  · exact lpChunk3_6_44
  · exact lpChunk3_6_45
  · exact lpChunk3_6_46
  · exact lpChunk3_6_47
  · exact lpChunk3_6_48
  · exact lpChunk3_6_49
  · exact lpChunk3_6_50
  · exact lpChunk3_6_51
  · exact lpChunk3_6_52
  · exact lpChunk3_6_53
  · exact lpChunk3_6_54
  · exact lpChunk3_6_55
  · exact lpChunk3_6_56
  · exact lpChunk3_6_57
  · exact lpChunk3_6_58
  · exact lpChunk3_6_59
  · exact lpChunk3_6_60
  · exact lpChunk3_6_61
  · exact lpChunk3_6_62
  · exact lpChunk3_6_63
def lpNode3_6 : ShapeUnsat 10 tenOrbitShape3 lpAssume3_6 := .leaf lpCombo3_6
  (lpPass_from_cached_chunks tenOrbitShape3 (shapeKnown 10 tenOrbitShape3) lpAssume3_6 lpCombo3_6 tenOrbitSlotMask3 tenOrbitSlotMask3_checked (fun j => lpChunkClaim3_6[j]!)
    (by decide +kernel) lpAll3_6 (by decide +kernel))

#print axioms lpNode3_6

end UnionClosedBoundary.FiniteMask
