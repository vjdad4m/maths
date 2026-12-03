import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_06_00 : ∀ j : Fin 32,Valid (chunkMask 6 0 j) := by decide

theorem cert_06_01 : ∀ j : Fin 32,Valid (chunkMask 6 1 j) := by decide

theorem cert_06_02 : ∀ j : Fin 32,Valid (chunkMask 6 2 j) := by decide

theorem cert_06_03 : ∀ j : Fin 32,Valid (chunkMask 6 3 j) := by decide

theorem cert_06_04 : ∀ j : Fin 32,Valid (chunkMask 6 4 j) := by decide

theorem cert_06_05 : ∀ j : Fin 32,Valid (chunkMask 6 5 j) := by decide

theorem cert_06_06 : ∀ j : Fin 32,Valid (chunkMask 6 6 j) := by decide

theorem cert_06_07 : ∀ j : Fin 32,Valid (chunkMask 6 7 j) := by decide

theorem cert_06_08 : ∀ j : Fin 32,Valid (chunkMask 6 8 j) := by decide

theorem cert_06_09 : ∀ j : Fin 32,Valid (chunkMask 6 9 j) := by decide

theorem cert_06_10 : ∀ j : Fin 32,Valid (chunkMask 6 10 j) := by decide

theorem cert_06_11 : ∀ j : Fin 32,Valid (chunkMask 6 11 j) := by decide

theorem cert_06_12 : ∀ j : Fin 32,Valid (chunkMask 6 12 j) := by decide

theorem cert_06_13 : ∀ j : Fin 32,Valid (chunkMask 6 13 j) := by decide

theorem cert_06_14 : ∀ j : Fin 32,Valid (chunkMask 6 14 j) := by decide

theorem cert_06_15 : ∀ j : Fin 32,Valid (chunkMask 6 15 j) := by decide

theorem checked_06 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 6 i j) := by
  fin_cases i <;> first | exact cert_06_00 | exact cert_06_01 | exact cert_06_02 | exact cert_06_03 | exact cert_06_04 | exact cert_06_05 | exact cert_06_06 | exact cert_06_07 | exact cert_06_08 | exact cert_06_09 | exact cert_06_10 | exact cert_06_11 | exact cert_06_12 | exact cert_06_13 | exact cert_06_14 | exact cert_06_15

end DagSix
