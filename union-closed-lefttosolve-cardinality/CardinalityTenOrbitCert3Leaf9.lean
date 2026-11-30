import CardinalityTenOrbitCert3Data
import CardinalityTenOrbitCert3Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim3_9 : List ℤ := [0, 0, 0, -22, 0, -24, -23, -94, 0, 0, 0, 0, 0, 0, 0, 0, 0, -14, -14, -47, -14, -57, -44, -105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, -2, -39, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -21, -1, -21, -23, -53, 0, -2, -2, -12, -2, -16, -11, -66]
private theorem lpChunk3_9_0 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_1 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_2 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_3 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 3 = (-22:ℤ) := by decide +kernel
private theorem lpChunk3_9_4 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_5 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 5 = (-24:ℤ) := by decide +kernel
private theorem lpChunk3_9_6 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 6 = (-23:ℤ) := by decide +kernel
private theorem lpChunk3_9_7 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 7 = (-94:ℤ) := by decide +kernel
private theorem lpChunk3_9_8 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_9 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_10 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_11 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_12 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_13 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_14 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_15 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_16 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_17 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 17 = (-14:ℤ) := by decide +kernel
private theorem lpChunk3_9_18 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 18 = (-14:ℤ) := by decide +kernel
private theorem lpChunk3_9_19 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 19 = (-47:ℤ) := by decide +kernel
private theorem lpChunk3_9_20 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 20 = (-14:ℤ) := by decide +kernel
private theorem lpChunk3_9_21 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 21 = (-57:ℤ) := by decide +kernel
private theorem lpChunk3_9_22 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 22 = (-44:ℤ) := by decide +kernel
private theorem lpChunk3_9_23 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 23 = (-105:ℤ) := by decide +kernel
private theorem lpChunk3_9_24 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_25 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_26 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_27 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_28 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_29 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_30 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_31 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_32 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_33 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_34 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_35 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 35 = (-2:ℤ) := by decide +kernel
private theorem lpChunk3_9_36 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_37 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 37 = (-2:ℤ) := by decide +kernel
private theorem lpChunk3_9_38 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 38 = (-2:ℤ) := by decide +kernel
private theorem lpChunk3_9_39 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 39 = (-39:ℤ) := by decide +kernel
private theorem lpChunk3_9_40 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_41 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_42 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_43 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_44 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_45 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_46 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_47 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_48 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_49 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 49 = (-1:ℤ) := by decide +kernel
private theorem lpChunk3_9_50 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 50 = (-1:ℤ) := by decide +kernel
private theorem lpChunk3_9_51 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 51 = (-21:ℤ) := by decide +kernel
private theorem lpChunk3_9_52 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 52 = (-1:ℤ) := by decide +kernel
private theorem lpChunk3_9_53 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 53 = (-21:ℤ) := by decide +kernel
private theorem lpChunk3_9_54 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 54 = (-23:ℤ) := by decide +kernel
private theorem lpChunk3_9_55 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 55 = (-53:ℤ) := by decide +kernel
private theorem lpChunk3_9_56 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_9_57 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 57 = (-2:ℤ) := by decide +kernel
private theorem lpChunk3_9_58 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 58 = (-2:ℤ) := by decide +kernel
private theorem lpChunk3_9_59 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 59 = (-12:ℤ) := by decide +kernel
private theorem lpChunk3_9_60 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 60 = (-2:ℤ) := by decide +kernel
private theorem lpChunk3_9_61 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 61 = (-16:ℤ) := by decide +kernel
private theorem lpChunk3_9_62 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 62 = (-11:ℤ) := by decide +kernel
private theorem lpChunk3_9_63 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 63 = (-66:ℤ) := by decide +kernel
private theorem lpAll3_9 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_9 j.val = lpChunkClaim3_9[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk3_9_0
  · exact lpChunk3_9_1
  · exact lpChunk3_9_2
  · exact lpChunk3_9_3
  · exact lpChunk3_9_4
  · exact lpChunk3_9_5
  · exact lpChunk3_9_6
  · exact lpChunk3_9_7
  · exact lpChunk3_9_8
  · exact lpChunk3_9_9
  · exact lpChunk3_9_10
  · exact lpChunk3_9_11
  · exact lpChunk3_9_12
  · exact lpChunk3_9_13
  · exact lpChunk3_9_14
  · exact lpChunk3_9_15
  · exact lpChunk3_9_16
  · exact lpChunk3_9_17
  · exact lpChunk3_9_18
  · exact lpChunk3_9_19
  · exact lpChunk3_9_20
  · exact lpChunk3_9_21
  · exact lpChunk3_9_22
  · exact lpChunk3_9_23
  · exact lpChunk3_9_24
  · exact lpChunk3_9_25
  · exact lpChunk3_9_26
  · exact lpChunk3_9_27
  · exact lpChunk3_9_28
  · exact lpChunk3_9_29
  · exact lpChunk3_9_30
  · exact lpChunk3_9_31
  · exact lpChunk3_9_32
  · exact lpChunk3_9_33
  · exact lpChunk3_9_34
  · exact lpChunk3_9_35
  · exact lpChunk3_9_36
  · exact lpChunk3_9_37
  · exact lpChunk3_9_38
  · exact lpChunk3_9_39
  · exact lpChunk3_9_40
  · exact lpChunk3_9_41
  · exact lpChunk3_9_42
  · exact lpChunk3_9_43
  · exact lpChunk3_9_44
  · exact lpChunk3_9_45
  · exact lpChunk3_9_46
  · exact lpChunk3_9_47
  · exact lpChunk3_9_48
  · exact lpChunk3_9_49
  · exact lpChunk3_9_50
  · exact lpChunk3_9_51
  · exact lpChunk3_9_52
  · exact lpChunk3_9_53
  · exact lpChunk3_9_54
  · exact lpChunk3_9_55
  · exact lpChunk3_9_56
  · exact lpChunk3_9_57
  · exact lpChunk3_9_58
  · exact lpChunk3_9_59
  · exact lpChunk3_9_60
  · exact lpChunk3_9_61
  · exact lpChunk3_9_62
  · exact lpChunk3_9_63
def lpNode3_9 : ShapeUnsat 10 tenOrbitShape3 lpAssume3_9 := .leaf lpCombo3_9
  (lpPass_from_cached_chunks tenOrbitShape3 (shapeKnown 10 tenOrbitShape3) lpAssume3_9 lpCombo3_9 tenOrbitSlotMask3 tenOrbitSlotMask3_checked (fun j => lpChunkClaim3_9[j]!)
    (by decide +kernel) lpAll3_9 (by decide +kernel))

#print axioms lpNode3_9

end UnionClosedBoundary.FiniteMask
