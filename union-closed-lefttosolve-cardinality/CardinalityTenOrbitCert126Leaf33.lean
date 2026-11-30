import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitCert126Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim126_33 : List ℤ := [0, -7, -8, -22, 0, -6, -7, -25, 0, -3, -2, -21, 0, 0, 0, 0, 0, -3, -3, -20, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, -20, 0, -2, -6, -22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -18, 0, 0, 0, 0, 0, 0, 0, -20, 0, 0, 0, -19, 0, 0, 0, -40]
private theorem lpChunk126_33_0 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_1 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 1 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_33_2 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 2 = (-8:ℤ) := by decide +kernel
private theorem lpChunk126_33_3 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 3 = (-22:ℤ) := by decide +kernel
private theorem lpChunk126_33_4 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_5 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 5 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_33_6 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 6 = (-7:ℤ) := by decide +kernel
private theorem lpChunk126_33_7 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 7 = (-25:ℤ) := by decide +kernel
private theorem lpChunk126_33_8 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_9 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 9 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_33_10 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 10 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_33_11 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 11 = (-21:ℤ) := by decide +kernel
private theorem lpChunk126_33_12 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_13 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_14 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_15 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_16 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 16 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_17 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 17 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_33_18 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 18 = (-3:ℤ) := by decide +kernel
private theorem lpChunk126_33_19 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 19 = (-20:ℤ) := by decide +kernel
private theorem lpChunk126_33_20 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_21 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_22 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 22 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_23 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_24 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_25 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 25 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_33_26 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 26 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_27 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_28 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_29 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_30 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_31 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 31 = (-20:ℤ) := by decide +kernel
private theorem lpChunk126_33_32 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 32 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_33 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 33 = (-2:ℤ) := by decide +kernel
private theorem lpChunk126_33_34 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 34 = (-6:ℤ) := by decide +kernel
private theorem lpChunk126_33_35 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 35 = (-22:ℤ) := by decide +kernel
private theorem lpChunk126_33_36 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 36 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_37 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_38 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 38 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_39 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_40 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_41 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_42 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 42 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_43 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_44 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_45 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_46 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 46 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_47 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 47 = (-18:ℤ) := by decide +kernel
private theorem lpChunk126_33_48 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 48 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_49 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_50 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 50 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_51 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_52 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 52 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_53 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_54 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 54 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_55 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 55 = (-20:ℤ) := by decide +kernel
private theorem lpChunk126_33_56 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_57 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_58 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 58 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_59 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 59 = (-19:ℤ) := by decide +kernel
private theorem lpChunk126_33_60 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_61 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_62 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 62 = (0:ℤ) := by decide +kernel
private theorem lpChunk126_33_63 : lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 63 = (-40:ℤ) := by decide +kernel
private theorem lpAll126_33 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask126 lpCombo126_33 j.val = lpChunkClaim126_33[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk126_33_0
  · exact lpChunk126_33_1
  · exact lpChunk126_33_2
  · exact lpChunk126_33_3
  · exact lpChunk126_33_4
  · exact lpChunk126_33_5
  · exact lpChunk126_33_6
  · exact lpChunk126_33_7
  · exact lpChunk126_33_8
  · exact lpChunk126_33_9
  · exact lpChunk126_33_10
  · exact lpChunk126_33_11
  · exact lpChunk126_33_12
  · exact lpChunk126_33_13
  · exact lpChunk126_33_14
  · exact lpChunk126_33_15
  · exact lpChunk126_33_16
  · exact lpChunk126_33_17
  · exact lpChunk126_33_18
  · exact lpChunk126_33_19
  · exact lpChunk126_33_20
  · exact lpChunk126_33_21
  · exact lpChunk126_33_22
  · exact lpChunk126_33_23
  · exact lpChunk126_33_24
  · exact lpChunk126_33_25
  · exact lpChunk126_33_26
  · exact lpChunk126_33_27
  · exact lpChunk126_33_28
  · exact lpChunk126_33_29
  · exact lpChunk126_33_30
  · exact lpChunk126_33_31
  · exact lpChunk126_33_32
  · exact lpChunk126_33_33
  · exact lpChunk126_33_34
  · exact lpChunk126_33_35
  · exact lpChunk126_33_36
  · exact lpChunk126_33_37
  · exact lpChunk126_33_38
  · exact lpChunk126_33_39
  · exact lpChunk126_33_40
  · exact lpChunk126_33_41
  · exact lpChunk126_33_42
  · exact lpChunk126_33_43
  · exact lpChunk126_33_44
  · exact lpChunk126_33_45
  · exact lpChunk126_33_46
  · exact lpChunk126_33_47
  · exact lpChunk126_33_48
  · exact lpChunk126_33_49
  · exact lpChunk126_33_50
  · exact lpChunk126_33_51
  · exact lpChunk126_33_52
  · exact lpChunk126_33_53
  · exact lpChunk126_33_54
  · exact lpChunk126_33_55
  · exact lpChunk126_33_56
  · exact lpChunk126_33_57
  · exact lpChunk126_33_58
  · exact lpChunk126_33_59
  · exact lpChunk126_33_60
  · exact lpChunk126_33_61
  · exact lpChunk126_33_62
  · exact lpChunk126_33_63
def lpNode126_33 : ShapeUnsat 10 tenOrbitShape126 lpAssume126_33 := .leaf lpCombo126_33
  (lpPass_from_cached_chunks tenOrbitShape126 (shapeKnown 10 tenOrbitShape126) lpAssume126_33 lpCombo126_33 tenOrbitSlotMask126 tenOrbitSlotMask126_checked (fun j => lpChunkClaim126_33[j]!)
    (by decide +kernel) lpAll126_33 (by decide +kernel))

#print axioms lpNode126_33

end UnionClosedBoundary.FiniteMask
