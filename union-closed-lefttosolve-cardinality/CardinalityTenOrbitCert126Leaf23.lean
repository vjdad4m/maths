import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitCert126Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim126_23 : List ℤ := [0, 0, 0, 0, 0, 0, -16, -19, 0, 0, 0, 0, 0, 0, -19, -11, 0, 0, 0, 0, 0, 0, -14, -11, 0, 0, 0, 0, 0, 0, -5, -10, 0, 0, -16, -13, -15, -13, -54, -46, 0, 0, -18, -4, -13, -4, -34, -26, 0, 0, -13, -5, -13, -5, -45, -23, 0, 0, -10, -10, -5, -11, -30, -64]
private theorem lpChunk126_23_0 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_1 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_2 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 2 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_3 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_4 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_5 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_6 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 6 = (-16:ℤ) := by decide +kernel
private theorem lpChunk126_23_7 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 7 = (-19:ℤ) := by decide +kernel
private theorem lpChunk126_23_8 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_9 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_10 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_11 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_12 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_13 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_14 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 14 = (-19:ℤ) := by decide +kernel
private theorem lpChunk126_23_15 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 15 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_23_16 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_17 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_18 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 18 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_19 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_20 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_21 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_22 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 22 = (-14:ℤ) := by decide +kernel
private theorem lpChunk126_23_23 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 23 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_23_24 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_25 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_26 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_27 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_28 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_29 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_30 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 30 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_23_31 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 31 = (-10:ℤ) := by decide +kernel
private theorem lpChunk126_23_32 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_33 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_34 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 34 = (-16:ℤ) := by decide +kernel
private theorem lpChunk126_23_35 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 35 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_23_36 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 36 = (-15:ℤ) := by decide +kernel
private theorem lpChunk126_23_37 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 37 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_23_38 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 38 = (-54:ℤ) := by decide +kernel
private theorem lpChunk126_23_39 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 39 = (-46:ℤ) := by decide +kernel
private theorem lpChunk126_23_40 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_41 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_42 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 42 = (-18:ℤ) := by decide +kernel
private theorem lpChunk126_23_43 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 43 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_23_44 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 44 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_23_45 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 45 = (-4:ℤ) := by decide +kernel
private theorem lpChunk126_23_46 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 46 = (-34:ℤ) := by decide +kernel
private theorem lpChunk126_23_47 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 47 = (-26:ℤ) := by decide +kernel
private theorem lpChunk126_23_48 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_49 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_50 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 50 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_23_51 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 51 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_23_52 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 52 = (-13:ℤ) := by decide +kernel
private theorem lpChunk126_23_53 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 53 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_23_54 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 54 = (-45:ℤ) := by decide +kernel
private theorem lpChunk126_23_55 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 55 = (-23:ℤ) := by decide +kernel
private theorem lpChunk126_23_56 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_57 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_23_58 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 58 = (-10:ℤ) := by decide +kernel
private theorem lpChunk126_23_59 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 59 = (-10:ℤ) := by decide +kernel
private theorem lpChunk126_23_60 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 60 = (-5:ℤ) := by decide +kernel
private theorem lpChunk126_23_61 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 61 = (-11:ℤ) := by decide +kernel
private theorem lpChunk126_23_62 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 62 = (-30:ℤ) := by decide +kernel
private theorem lpChunk126_23_63 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 63 = (-64:ℤ) := by decide +kernel
private theorem lpAll126_23 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_23 j.val = lpChunkClaim126_23[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk126_23_0
  · exact lpChunk126_23_1
  · exact lpChunk126_23_2
  · exact lpChunk126_23_3
  · exact lpChunk126_23_4
  · exact lpChunk126_23_5
  · exact lpChunk126_23_6
  · exact lpChunk126_23_7
  · exact lpChunk126_23_8
  · exact lpChunk126_23_9
  · exact lpChunk126_23_10
  · exact lpChunk126_23_11
  · exact lpChunk126_23_12
  · exact lpChunk126_23_13
  · exact lpChunk126_23_14
  · exact lpChunk126_23_15
  · exact lpChunk126_23_16
  · exact lpChunk126_23_17
  · exact lpChunk126_23_18
  · exact lpChunk126_23_19
  · exact lpChunk126_23_20
  · exact lpChunk126_23_21
  · exact lpChunk126_23_22
  · exact lpChunk126_23_23
  · exact lpChunk126_23_24
  · exact lpChunk126_23_25
  · exact lpChunk126_23_26
  · exact lpChunk126_23_27
  · exact lpChunk126_23_28
  · exact lpChunk126_23_29
  · exact lpChunk126_23_30
  · exact lpChunk126_23_31
  · exact lpChunk126_23_32
  · exact lpChunk126_23_33
  · exact lpChunk126_23_34
  · exact lpChunk126_23_35
  · exact lpChunk126_23_36
  · exact lpChunk126_23_37
  · exact lpChunk126_23_38
  · exact lpChunk126_23_39
  · exact lpChunk126_23_40
  · exact lpChunk126_23_41
  · exact lpChunk126_23_42
  · exact lpChunk126_23_43
  · exact lpChunk126_23_44
  · exact lpChunk126_23_45
  · exact lpChunk126_23_46
  · exact lpChunk126_23_47
  · exact lpChunk126_23_48
  · exact lpChunk126_23_49
  · exact lpChunk126_23_50
  · exact lpChunk126_23_51
  · exact lpChunk126_23_52
  · exact lpChunk126_23_53
  · exact lpChunk126_23_54
  · exact lpChunk126_23_55
  · exact lpChunk126_23_56
  · exact lpChunk126_23_57
  · exact lpChunk126_23_58
  · exact lpChunk126_23_59
  · exact lpChunk126_23_60
  · exact lpChunk126_23_61
  · exact lpChunk126_23_62
  · exact lpChunk126_23_63
def lpNode126_23 : ShapeUnsat 10 tenOrbitShape126 lpAssume126_23 := .leaf lpCombo126_23
  (lpPass_from_cached_chunks tenOrbitShape126 (shapeKnown 10 tenOrbitShape126) lpAssume126_23 lpCombo126_23 tenOrbitSlotMask126 tenOrbitSlotMask126_checked (fun j => lpChunkClaim126_23[j]!)
    (by decide +kernel) lpAll126_23 (by decide +kernel))

#print axioms lpNode126_23

end UnionClosedBoundary.FiniteMask
