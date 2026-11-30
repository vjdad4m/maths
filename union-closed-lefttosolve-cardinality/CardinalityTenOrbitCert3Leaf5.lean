import CardinalityTenOrbitCert3Data
import CardinalityTenOrbitCert3Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim3_5 : List ℤ := [-5, -24, -28, -64, -27, -63, -64, -112, 0, 0, 0, 0, 0, 0, 0, 0, -1, -3, -3, -3, -3, -3, -3, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -3, -3, -3, -3, -3, -3, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, -9]
private theorem lpChunk3_5_0 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 0 = (-5:ℤ) := by decide +kernel
private theorem lpChunk3_5_1 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 1 = (-24:ℤ) := by decide +kernel
private theorem lpChunk3_5_2 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 2 = (-28:ℤ) := by decide +kernel
private theorem lpChunk3_5_3 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 3 = (-64:ℤ) := by decide +kernel
private theorem lpChunk3_5_4 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 4 = (-27:ℤ) := by decide +kernel
private theorem lpChunk3_5_5 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 5 = (-63:ℤ) := by decide +kernel
private theorem lpChunk3_5_6 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 6 = (-64:ℤ) := by decide +kernel
private theorem lpChunk3_5_7 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 7 = (-112:ℤ) := by decide +kernel
private theorem lpChunk3_5_8 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_9 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_10 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_11 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_12 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_13 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_14 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_15 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_16 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 16 = (-1:ℤ) := by decide +kernel
private theorem lpChunk3_5_17 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 17 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_5_18 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 18 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_5_19 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 19 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_5_20 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 20 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_5_21 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 21 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_5_22 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 22 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_5_23 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 23 = (-1:ℤ) := by decide +kernel
private theorem lpChunk3_5_24 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_25 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_26 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_27 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_28 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_29 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_30 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_31 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_32 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 32 = (-1:ℤ) := by decide +kernel
private theorem lpChunk3_5_33 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 33 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_5_34 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 34 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_5_35 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 35 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_5_36 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 36 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_5_37 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 37 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_5_38 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 38 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_5_39 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 39 = (-1:ℤ) := by decide +kernel
private theorem lpChunk3_5_40 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_41 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_42 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_43 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_44 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_45 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_46 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_47 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_48 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_49 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_50 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_51 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_52 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_53 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_54 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_55 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 55 = (-3:ℤ) := by decide +kernel
private theorem lpChunk3_5_56 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_57 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_58 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_59 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_60 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_61 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_62 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk3_5_63 : lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 63 = (-9:ℤ) := by decide +kernel
private theorem lpAll3_5 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask3 lpCombo3_5 j.val = lpChunkClaim3_5[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk3_5_0
  · exact lpChunk3_5_1
  · exact lpChunk3_5_2
  · exact lpChunk3_5_3
  · exact lpChunk3_5_4
  · exact lpChunk3_5_5
  · exact lpChunk3_5_6
  · exact lpChunk3_5_7
  · exact lpChunk3_5_8
  · exact lpChunk3_5_9
  · exact lpChunk3_5_10
  · exact lpChunk3_5_11
  · exact lpChunk3_5_12
  · exact lpChunk3_5_13
  · exact lpChunk3_5_14
  · exact lpChunk3_5_15
  · exact lpChunk3_5_16
  · exact lpChunk3_5_17
  · exact lpChunk3_5_18
  · exact lpChunk3_5_19
  · exact lpChunk3_5_20
  · exact lpChunk3_5_21
  · exact lpChunk3_5_22
  · exact lpChunk3_5_23
  · exact lpChunk3_5_24
  · exact lpChunk3_5_25
  · exact lpChunk3_5_26
  · exact lpChunk3_5_27
  · exact lpChunk3_5_28
  · exact lpChunk3_5_29
  · exact lpChunk3_5_30
  · exact lpChunk3_5_31
  · exact lpChunk3_5_32
  · exact lpChunk3_5_33
  · exact lpChunk3_5_34
  · exact lpChunk3_5_35
  · exact lpChunk3_5_36
  · exact lpChunk3_5_37
  · exact lpChunk3_5_38
  · exact lpChunk3_5_39
  · exact lpChunk3_5_40
  · exact lpChunk3_5_41
  · exact lpChunk3_5_42
  · exact lpChunk3_5_43
  · exact lpChunk3_5_44
  · exact lpChunk3_5_45
  · exact lpChunk3_5_46
  · exact lpChunk3_5_47
  · exact lpChunk3_5_48
  · exact lpChunk3_5_49
  · exact lpChunk3_5_50
  · exact lpChunk3_5_51
  · exact lpChunk3_5_52
  · exact lpChunk3_5_53
  · exact lpChunk3_5_54
  · exact lpChunk3_5_55
  · exact lpChunk3_5_56
  · exact lpChunk3_5_57
  · exact lpChunk3_5_58
  · exact lpChunk3_5_59
  · exact lpChunk3_5_60
  · exact lpChunk3_5_61
  · exact lpChunk3_5_62
  · exact lpChunk3_5_63
def lpNode3_5 : ShapeUnsat 10 tenOrbitShape3 lpAssume3_5 := .leaf lpCombo3_5
  (lpPass_from_cached_chunks tenOrbitShape3 (shapeKnown 10 tenOrbitShape3) lpAssume3_5 lpCombo3_5 tenOrbitSlotMask3 tenOrbitSlotMask3_checked (fun j => lpChunkClaim3_5[j]!)
    (by decide +kernel) lpAll3_5 (by decide +kernel))

#print axioms lpNode3_5

end UnionClosedBoundary.FiniteMask
