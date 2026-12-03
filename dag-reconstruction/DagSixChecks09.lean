import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_09_00 : ∀ j : Fin 32,Valid (chunkMask 9 0 j) := by decide

theorem cert_09_01 : ∀ j : Fin 32,Valid (chunkMask 9 1 j) := by decide

theorem cert_09_02 : ∀ j : Fin 32,Valid (chunkMask 9 2 j) := by decide

theorem cert_09_03 : ∀ j : Fin 32,Valid (chunkMask 9 3 j) := by decide

theorem cert_09_04 : ∀ j : Fin 32,Valid (chunkMask 9 4 j) := by decide

theorem cert_09_05 : ∀ j : Fin 32,Valid (chunkMask 9 5 j) := by decide

theorem cert_09_06 : ∀ j : Fin 32,Valid (chunkMask 9 6 j) := by decide

theorem cert_09_07 : ∀ j : Fin 32,Valid (chunkMask 9 7 j) := by decide

theorem cert_09_08 : ∀ j : Fin 32,Valid (chunkMask 9 8 j) := by decide

theorem cert_09_09 : ∀ j : Fin 32,Valid (chunkMask 9 9 j) := by decide

theorem cert_09_10 : ∀ j : Fin 32,Valid (chunkMask 9 10 j) := by decide

theorem cert_09_11 : ∀ j : Fin 32,Valid (chunkMask 9 11 j) := by decide

theorem cert_09_12 : ∀ j : Fin 32,Valid (chunkMask 9 12 j) := by decide

theorem cert_09_13 : ∀ j : Fin 32,Valid (chunkMask 9 13 j) := by decide

theorem cert_09_14 : ∀ j : Fin 32,Valid (chunkMask 9 14 j) := by decide

theorem cert_09_15 : ∀ j : Fin 32,Valid (chunkMask 9 15 j) := by decide

theorem checked_09 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 9 i j) := by
  fin_cases i <;> first | exact cert_09_00 | exact cert_09_01 | exact cert_09_02 | exact cert_09_03 | exact cert_09_04 | exact cert_09_05 | exact cert_09_06 | exact cert_09_07 | exact cert_09_08 | exact cert_09_09 | exact cert_09_10 | exact cert_09_11 | exact cert_09_12 | exact cert_09_13 | exact cert_09_14 | exact cert_09_15

end DagSix
