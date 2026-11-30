import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitCert35Slots
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private def lpChunkClaim35_26 : List ℤ := [-1, 0, -19, 0, 0, 0, -6, 0, -1, 0, -18, 0, 0, 0, 0, 0, -4, 0, -40, 0, 0, 0, -11, 0, -4, 0, -14, 0, 0, 0, -2, 0, -19, 0, -64, 0, -6, 0, -18, 0, -19, 0, -79, 0, -2, 0, -24, 0, -41, 0, -70, 0, -11, 0, -19, 0, -28, 0, -88, 0, -1, 0, -23, -19]
private theorem lpChunk35_26_0 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 0 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_26_1 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 1 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_2 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 2 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_26_3 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 3 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_4 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 4 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_5 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 5 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_6 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 6 = (-6:ℤ) := by decide +kernel
private theorem lpChunk35_26_7 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 7 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_8 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 8 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_26_9 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 9 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_10 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 10 = (-18:ℤ) := by decide +kernel
private theorem lpChunk35_26_11 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 11 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_12 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 12 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_13 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 13 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_14 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 14 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_15 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 15 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_16 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 16 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_26_17 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 17 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_18 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 18 = (-40:ℤ) := by decide +kernel
private theorem lpChunk35_26_19 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 19 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_20 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 20 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_21 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 21 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_22 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 22 = (-11:ℤ) := by decide +kernel
private theorem lpChunk35_26_23 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 23 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_24 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 24 = (-4:ℤ) := by decide +kernel
private theorem lpChunk35_26_25 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 25 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_26 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 26 = (-14:ℤ) := by decide +kernel
private theorem lpChunk35_26_27 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 27 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_28 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 28 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_29 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 29 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_30 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 30 = (-2:ℤ) := by decide +kernel
private theorem lpChunk35_26_31 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 31 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_32 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 32 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_26_33 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 33 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_34 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 34 = (-64:ℤ) := by decide +kernel
private theorem lpChunk35_26_35 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 35 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_36 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 36 = (-6:ℤ) := by decide +kernel
private theorem lpChunk35_26_37 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 37 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_38 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 38 = (-18:ℤ) := by decide +kernel
private theorem lpChunk35_26_39 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 39 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_40 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 40 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_26_41 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 41 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_42 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 42 = (-79:ℤ) := by decide +kernel
private theorem lpChunk35_26_43 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 43 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_44 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 44 = (-2:ℤ) := by decide +kernel
private theorem lpChunk35_26_45 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 45 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_46 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 46 = (-24:ℤ) := by decide +kernel
private theorem lpChunk35_26_47 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 47 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_48 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 48 = (-41:ℤ) := by decide +kernel
private theorem lpChunk35_26_49 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 49 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_50 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 50 = (-70:ℤ) := by decide +kernel
private theorem lpChunk35_26_51 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 51 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_52 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 52 = (-11:ℤ) := by decide +kernel
private theorem lpChunk35_26_53 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 53 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_54 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 54 = (-19:ℤ) := by decide +kernel
private theorem lpChunk35_26_55 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 55 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_56 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 56 = (-28:ℤ) := by decide +kernel
private theorem lpChunk35_26_57 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 57 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_58 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 58 = (-88:ℤ) := by decide +kernel
private theorem lpChunk35_26_59 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 59 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_60 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 60 = (-1:ℤ) := by decide +kernel
private theorem lpChunk35_26_61 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 61 = (0:ℤ) := by decide +kernel
private theorem lpChunk35_26_62 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 62 = (-23:ℤ) := by decide +kernel
private theorem lpChunk35_26_63 : lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 63 = (-19:ℤ) := by decide +kernel
private theorem lpAll35_26 : ∀ j : Fin 64, lpCachedChunkValue tenOrbitSlotMask35 lpCombo35_26 j.val = lpChunkClaim35_26[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunk35_26_0
  · exact lpChunk35_26_1
  · exact lpChunk35_26_2
  · exact lpChunk35_26_3
  · exact lpChunk35_26_4
  · exact lpChunk35_26_5
  · exact lpChunk35_26_6
  · exact lpChunk35_26_7
  · exact lpChunk35_26_8
  · exact lpChunk35_26_9
  · exact lpChunk35_26_10
  · exact lpChunk35_26_11
  · exact lpChunk35_26_12
  · exact lpChunk35_26_13
  · exact lpChunk35_26_14
  · exact lpChunk35_26_15
  · exact lpChunk35_26_16
  · exact lpChunk35_26_17
  · exact lpChunk35_26_18
  · exact lpChunk35_26_19
  · exact lpChunk35_26_20
  · exact lpChunk35_26_21
  · exact lpChunk35_26_22
  · exact lpChunk35_26_23
  · exact lpChunk35_26_24
  · exact lpChunk35_26_25
  · exact lpChunk35_26_26
  · exact lpChunk35_26_27
  · exact lpChunk35_26_28
  · exact lpChunk35_26_29
  · exact lpChunk35_26_30
  · exact lpChunk35_26_31
  · exact lpChunk35_26_32
  · exact lpChunk35_26_33
  · exact lpChunk35_26_34
  · exact lpChunk35_26_35
  · exact lpChunk35_26_36
  · exact lpChunk35_26_37
  · exact lpChunk35_26_38
  · exact lpChunk35_26_39
  · exact lpChunk35_26_40
  · exact lpChunk35_26_41
  · exact lpChunk35_26_42
  · exact lpChunk35_26_43
  · exact lpChunk35_26_44
  · exact lpChunk35_26_45
  · exact lpChunk35_26_46
  · exact lpChunk35_26_47
  · exact lpChunk35_26_48
  · exact lpChunk35_26_49
  · exact lpChunk35_26_50
  · exact lpChunk35_26_51
  · exact lpChunk35_26_52
  · exact lpChunk35_26_53
  · exact lpChunk35_26_54
  · exact lpChunk35_26_55
  · exact lpChunk35_26_56
  · exact lpChunk35_26_57
  · exact lpChunk35_26_58
  · exact lpChunk35_26_59
  · exact lpChunk35_26_60
  · exact lpChunk35_26_61
  · exact lpChunk35_26_62
  · exact lpChunk35_26_63
def lpNode35_26 : ShapeUnsat 10 tenOrbitShape35 lpAssume35_26 := .leaf lpCombo35_26
  (lpPass_from_cached_chunks tenOrbitShape35 (shapeKnown 10 tenOrbitShape35) lpAssume35_26 lpCombo35_26 tenOrbitSlotMask35 tenOrbitSlotMask35_checked (fun j => lpChunkClaim35_26[j]!)
    (by decide +kernel) lpAll35_26 (by decide +kernel))

#print axioms lpNode35_26

end UnionClosedBoundary.FiniteMask
