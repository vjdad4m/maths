import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_49 : List ℤ := [0, 0, -21, 0, -4, 0, -45, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, -37, 0, -7, 0, -60, 0, 0, 0, -1, 0, 0, 0, 0, 0, -11, 0, -36, 0, -24, 0, -56, 0, 0, 0, -6, 0, 0, 0, -15, 0, -23, 0, -41, 0, -40, 0, -59, 0, 0, 0, -14, 0, 0, 0, -25, -18]
private theorem lpChunk35_49_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 0 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 2 = (-21:ℤ) := by decide +kernel
private theorem lpChunk35_49_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 4 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_49_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 6 = (-45:ℤ) := by decide +kernel
private theorem lpChunk35_49_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 8 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 10 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 16 = (-3:ℤ) := by decide +kernel
private theorem lpChunk35_49_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 18 = (-37:ℤ) := by decide +kernel
private theorem lpChunk35_49_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 20 = (-7:ℤ) := by decide +kernel
private theorem lpChunk35_49_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 22 = (-60:ℤ) := by decide +kernel
private theorem lpChunk35_49_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 24 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 26 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_49_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 30 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 32 = (-11:ℤ) := by decide +kernel
private theorem lpChunk35_49_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 34 = (-36:ℤ) := by decide +kernel
private theorem lpChunk35_49_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 36 = (-24:ℤ) := by decide +kernel
private theorem lpChunk35_49_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 38 = (-56:ℤ) := by decide +kernel
private theorem lpChunk35_49_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 40 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 42 = (-6:ℤ) := by decide +kernel
private theorem lpChunk35_49_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 44 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 46 = (-15:ℤ) := by decide +kernel
private theorem lpChunk35_49_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 48 = (-23:ℤ) := by decide +kernel
private theorem lpChunk35_49_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 50 = (-41:ℤ) := by decide +kernel
private theorem lpChunk35_49_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 52 = (-40:ℤ) := by decide +kernel
private theorem lpChunk35_49_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 54 = (-59:ℤ) := by decide +kernel
private theorem lpChunk35_49_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 56 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 58 = (-14:ℤ) := by decide +kernel
private theorem lpChunk35_49_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 60 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_49_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 62 = (-25:ℤ) := by decide +kernel
private theorem lpChunk35_49_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 63 = (-18:ℤ) := by decide +kernel
private theorem lpAll35_49 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_49 j.val = lpChunkClaim35_49[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_49_0
  · exact lpChunk35_49_1
  · exact lpChunk35_49_2
  · exact lpChunk35_49_3
  · exact lpChunk35_49_4
  · exact lpChunk35_49_5
  · exact lpChunk35_49_6
  · exact lpChunk35_49_7
  · exact lpChunk35_49_8
  · exact lpChunk35_49_9
  · exact lpChunk35_49_10
  · exact lpChunk35_49_11
  · exact lpChunk35_49_12
  · exact lpChunk35_49_13
  · exact lpChunk35_49_14
  · exact lpChunk35_49_15
  · exact lpChunk35_49_16
  · exact lpChunk35_49_17
  · exact lpChunk35_49_18
  · exact lpChunk35_49_19
  · exact lpChunk35_49_20
  · exact lpChunk35_49_21
  · exact lpChunk35_49_22
  · exact lpChunk35_49_23
  · exact lpChunk35_49_24
  · exact lpChunk35_49_25
  · exact lpChunk35_49_26
  · exact lpChunk35_49_27
  · exact lpChunk35_49_28
  · exact lpChunk35_49_29
  · exact lpChunk35_49_30
  · exact lpChunk35_49_31
  · exact lpChunk35_49_32
  · exact lpChunk35_49_33
  · exact lpChunk35_49_34
  · exact lpChunk35_49_35
  · exact lpChunk35_49_36
  · exact lpChunk35_49_37
  · exact lpChunk35_49_38
  · exact lpChunk35_49_39
  · exact lpChunk35_49_40
  · exact lpChunk35_49_41
  · exact lpChunk35_49_42
  · exact lpChunk35_49_43
  · exact lpChunk35_49_44
  · exact lpChunk35_49_45
  · exact lpChunk35_49_46
  · exact lpChunk35_49_47
  · exact lpChunk35_49_48
  · exact lpChunk35_49_49
  · exact lpChunk35_49_50
  · exact lpChunk35_49_51
  · exact lpChunk35_49_52
  · exact lpChunk35_49_53
  · exact lpChunk35_49_54
  · exact lpChunk35_49_55
  · exact lpChunk35_49_56
  · exact lpChunk35_49_57
  · exact lpChunk35_49_58
  · exact lpChunk35_49_59
  · exact lpChunk35_49_60
  · exact lpChunk35_49_61
  · exact lpChunk35_49_62
  · exact lpChunk35_49_63
def lpNode35_49 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_49 := .leaf lpCombo35_49
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_49 lpCombo35_49 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_49[j]!)
    (by decide +kernel) lpAll35_49 (by decide +kernel))

#print axioms lpNode35_49

end UnionClosedBoundary.FiniteMask
