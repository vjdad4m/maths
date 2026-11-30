import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_19 : List ℤ := [0, 0, -2, 0, -16, 0, -18, 0, -17, 0, -18, 0, -67, 0, -54, 0, -7, 0, -5, 0, -35, 0, -13, 0, -34, 0, -13, 0, -64, 0, -53, 0, 0, 0, 0, 0, -4, 0, -4, 0, -4, 0, -4, 0, -29, 0, -19, 0, 0, 0, 0, 0, -10, 0, 0, 0, -12, 0, 0, 0, -33, 0, -12, -6]
private theorem lpChunk35_19_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 2 = (-2:ℤ) := by decide +kernel
private theorem lpChunk35_19_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 4 = (-16:ℤ) := by decide +kernel
private theorem lpChunk35_19_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 6 = (-18:ℤ) := by decide +kernel
private theorem lpChunk35_19_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 8 = (-17:ℤ) := by decide +kernel
private theorem lpChunk35_19_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 10 = (-18:ℤ) := by decide +kernel
private theorem lpChunk35_19_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 12 = (-67:ℤ) := by decide +kernel
private theorem lpChunk35_19_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 14 = (-54:ℤ) := by decide +kernel
private theorem lpChunk35_19_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 16 = (-7:ℤ) := by decide +kernel
private theorem lpChunk35_19_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 18 = (-5:ℤ) := by decide +kernel
private theorem lpChunk35_19_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 20 = (-35:ℤ) := by decide +kernel
private theorem lpChunk35_19_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 22 = (-13:ℤ) := by decide +kernel
private theorem lpChunk35_19_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 24 = (-34:ℤ) := by decide +kernel
private theorem lpChunk35_19_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 26 = (-13:ℤ) := by decide +kernel
private theorem lpChunk35_19_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 28 = (-64:ℤ) := by decide +kernel
private theorem lpChunk35_19_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 30 = (-53:ℤ) := by decide +kernel
private theorem lpChunk35_19_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 34 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 36 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_19_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 38 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_19_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 40 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_19_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 42 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_19_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 44 = (-29:ℤ) := by decide +kernel
private theorem lpChunk35_19_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 46 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_19_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 52 = (-10:ℤ) := by decide +kernel
private theorem lpChunk35_19_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 56 = (-12:ℤ) := by decide +kernel
private theorem lpChunk35_19_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 60 = (-33:ℤ) := by decide +kernel
private theorem lpChunk35_19_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_19_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 62 = (-12:ℤ) := by decide +kernel
private theorem lpChunk35_19_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 63 = (-6:ℤ) := by decide +kernel
private theorem lpAll35_19 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_19 j.val = lpChunkClaim35_19[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_19_0
  · exact lpChunk35_19_1
  · exact lpChunk35_19_2
  · exact lpChunk35_19_3
  · exact lpChunk35_19_4
  · exact lpChunk35_19_5
  · exact lpChunk35_19_6
  · exact lpChunk35_19_7
  · exact lpChunk35_19_8
  · exact lpChunk35_19_9
  · exact lpChunk35_19_10
  · exact lpChunk35_19_11
  · exact lpChunk35_19_12
  · exact lpChunk35_19_13
  · exact lpChunk35_19_14
  · exact lpChunk35_19_15
  · exact lpChunk35_19_16
  · exact lpChunk35_19_17
  · exact lpChunk35_19_18
  · exact lpChunk35_19_19
  · exact lpChunk35_19_20
  · exact lpChunk35_19_21
  · exact lpChunk35_19_22
  · exact lpChunk35_19_23
  · exact lpChunk35_19_24
  · exact lpChunk35_19_25
  · exact lpChunk35_19_26
  · exact lpChunk35_19_27
  · exact lpChunk35_19_28
  · exact lpChunk35_19_29
  · exact lpChunk35_19_30
  · exact lpChunk35_19_31
  · exact lpChunk35_19_32
  · exact lpChunk35_19_33
  · exact lpChunk35_19_34
  · exact lpChunk35_19_35
  · exact lpChunk35_19_36
  · exact lpChunk35_19_37
  · exact lpChunk35_19_38
  · exact lpChunk35_19_39
  · exact lpChunk35_19_40
  · exact lpChunk35_19_41
  · exact lpChunk35_19_42
  · exact lpChunk35_19_43
  · exact lpChunk35_19_44
  · exact lpChunk35_19_45
  · exact lpChunk35_19_46
  · exact lpChunk35_19_47
  · exact lpChunk35_19_48
  · exact lpChunk35_19_49
  · exact lpChunk35_19_50
  · exact lpChunk35_19_51
  · exact lpChunk35_19_52
  · exact lpChunk35_19_53
  · exact lpChunk35_19_54
  · exact lpChunk35_19_55
  · exact lpChunk35_19_56
  · exact lpChunk35_19_57
  · exact lpChunk35_19_58
  · exact lpChunk35_19_59
  · exact lpChunk35_19_60
  · exact lpChunk35_19_61
  · exact lpChunk35_19_62
  · exact lpChunk35_19_63
def lpNode35_19 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_19 := .leaf lpCombo35_19
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_19 lpCombo35_19 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_19[j]!)
    (by decide +kernel) lpAll35_19 (by decide +kernel))

#print axioms lpNode35_19

end UnionClosedBoundary.FiniteMask
