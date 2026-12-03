import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_01_00 : ∀ j : Fin 32,Valid (chunkMask 1 0 j) := by decide

theorem cert_01_01 : ∀ j : Fin 32,Valid (chunkMask 1 1 j) := by decide

theorem cert_01_02 : ∀ j : Fin 32,Valid (chunkMask 1 2 j) := by decide

theorem cert_01_03 : ∀ j : Fin 32,Valid (chunkMask 1 3 j) := by decide

theorem cert_01_04 : ∀ j : Fin 32,Valid (chunkMask 1 4 j) := by decide

theorem cert_01_05 : ∀ j : Fin 32,Valid (chunkMask 1 5 j) := by decide

theorem cert_01_06 : ∀ j : Fin 32,Valid (chunkMask 1 6 j) := by decide

theorem cert_01_07 : ∀ j : Fin 32,Valid (chunkMask 1 7 j) := by decide

theorem cert_01_08 : ∀ j : Fin 32,Valid (chunkMask 1 8 j) := by decide

theorem cert_01_09 : ∀ j : Fin 32,Valid (chunkMask 1 9 j) := by decide

theorem cert_01_10 : ∀ j : Fin 32,Valid (chunkMask 1 10 j) := by decide

theorem cert_01_11 : ∀ j : Fin 32,Valid (chunkMask 1 11 j) := by decide

theorem cert_01_12 : ∀ j : Fin 32,Valid (chunkMask 1 12 j) := by decide

theorem cert_01_13 : ∀ j : Fin 32,Valid (chunkMask 1 13 j) := by decide

theorem cert_01_14 : ∀ j : Fin 32,Valid (chunkMask 1 14 j) := by decide

theorem cert_01_15 : ∀ j : Fin 32,Valid (chunkMask 1 15 j) := by decide

theorem checked_01 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 1 i j) := by
  fin_cases i <;> first | exact cert_01_00 | exact cert_01_01 | exact cert_01_02 | exact cert_01_03 | exact cert_01_04 | exact cert_01_05 | exact cert_01_06 | exact cert_01_07 | exact cert_01_08 | exact cert_01_09 | exact cert_01_10 | exact cert_01_11 | exact cert_01_12 | exact cert_01_13 | exact cert_01_14 | exact cert_01_15

end DagSix
