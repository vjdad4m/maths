import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_54_00 : ∀ j : Fin 32,Valid (chunkMask 54 0 j) := by decide

theorem cert_54_01 : ∀ j : Fin 32,Valid (chunkMask 54 1 j) := by decide

theorem cert_54_02 : ∀ j : Fin 32,Valid (chunkMask 54 2 j) := by decide

theorem cert_54_03 : ∀ j : Fin 32,Valid (chunkMask 54 3 j) := by decide

theorem cert_54_04 : ∀ j : Fin 32,Valid (chunkMask 54 4 j) := by decide

theorem cert_54_05 : ∀ j : Fin 32,Valid (chunkMask 54 5 j) := by decide

theorem cert_54_06 : ∀ j : Fin 32,Valid (chunkMask 54 6 j) := by decide

theorem cert_54_07 : ∀ j : Fin 32,Valid (chunkMask 54 7 j) := by decide

theorem cert_54_08 : ∀ j : Fin 32,Valid (chunkMask 54 8 j) := by decide

theorem cert_54_09 : ∀ j : Fin 32,Valid (chunkMask 54 9 j) := by decide

theorem cert_54_10 : ∀ j : Fin 32,Valid (chunkMask 54 10 j) := by decide

theorem cert_54_11 : ∀ j : Fin 32,Valid (chunkMask 54 11 j) := by decide

theorem cert_54_12 : ∀ j : Fin 32,Valid (chunkMask 54 12 j) := by decide

theorem cert_54_13 : ∀ j : Fin 32,Valid (chunkMask 54 13 j) := by decide

theorem cert_54_14 : ∀ j : Fin 32,Valid (chunkMask 54 14 j) := by decide

theorem cert_54_15 : ∀ j : Fin 32,Valid (chunkMask 54 15 j) := by decide

theorem checked_54 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 54 i j) := by
  fin_cases i <;> first | exact cert_54_00 | exact cert_54_01 | exact cert_54_02 | exact cert_54_03 | exact cert_54_04 | exact cert_54_05 | exact cert_54_06 | exact cert_54_07 | exact cert_54_08 | exact cert_54_09 | exact cert_54_10 | exact cert_54_11 | exact cert_54_12 | exact cert_54_13 | exact cert_54_14 | exact cert_54_15

end DagSix
