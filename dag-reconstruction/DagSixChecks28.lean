import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_28_00 : ∀ j : Fin 32,Valid (chunkMask 28 0 j) := by decide

theorem cert_28_01 : ∀ j : Fin 32,Valid (chunkMask 28 1 j) := by decide

theorem cert_28_02 : ∀ j : Fin 32,Valid (chunkMask 28 2 j) := by decide

theorem cert_28_03 : ∀ j : Fin 32,Valid (chunkMask 28 3 j) := by decide

theorem cert_28_04 : ∀ j : Fin 32,Valid (chunkMask 28 4 j) := by decide

theorem cert_28_05 : ∀ j : Fin 32,Valid (chunkMask 28 5 j) := by decide

theorem cert_28_06 : ∀ j : Fin 32,Valid (chunkMask 28 6 j) := by decide

theorem cert_28_07 : ∀ j : Fin 32,Valid (chunkMask 28 7 j) := by decide

theorem cert_28_08 : ∀ j : Fin 32,Valid (chunkMask 28 8 j) := by decide

theorem cert_28_09 : ∀ j : Fin 32,Valid (chunkMask 28 9 j) := by decide

theorem cert_28_10 : ∀ j : Fin 32,Valid (chunkMask 28 10 j) := by decide

theorem cert_28_11 : ∀ j : Fin 32,Valid (chunkMask 28 11 j) := by decide

theorem cert_28_12 : ∀ j : Fin 32,Valid (chunkMask 28 12 j) := by decide

theorem cert_28_13 : ∀ j : Fin 32,Valid (chunkMask 28 13 j) := by decide

theorem cert_28_14 : ∀ j : Fin 32,Valid (chunkMask 28 14 j) := by decide

theorem cert_28_15 : ∀ j : Fin 32,Valid (chunkMask 28 15 j) := by decide

theorem checked_28 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 28 i j) := by
  fin_cases i <;> first | exact cert_28_00 | exact cert_28_01 | exact cert_28_02 | exact cert_28_03 | exact cert_28_04 | exact cert_28_05 | exact cert_28_06 | exact cert_28_07 | exact cert_28_08 | exact cert_28_09 | exact cert_28_10 | exact cert_28_11 | exact cert_28_12 | exact cert_28_13 | exact cert_28_14 | exact cert_28_15

end DagSix
