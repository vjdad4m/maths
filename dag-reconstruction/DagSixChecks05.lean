import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_05_00 : ∀ j : Fin 32,Valid (chunkMask 5 0 j) := by decide

theorem cert_05_01 : ∀ j : Fin 32,Valid (chunkMask 5 1 j) := by decide

theorem cert_05_02 : ∀ j : Fin 32,Valid (chunkMask 5 2 j) := by decide

theorem cert_05_03 : ∀ j : Fin 32,Valid (chunkMask 5 3 j) := by decide

theorem cert_05_04 : ∀ j : Fin 32,Valid (chunkMask 5 4 j) := by decide

theorem cert_05_05 : ∀ j : Fin 32,Valid (chunkMask 5 5 j) := by decide

theorem cert_05_06 : ∀ j : Fin 32,Valid (chunkMask 5 6 j) := by decide

theorem cert_05_07 : ∀ j : Fin 32,Valid (chunkMask 5 7 j) := by decide

theorem cert_05_08 : ∀ j : Fin 32,Valid (chunkMask 5 8 j) := by decide

theorem cert_05_09 : ∀ j : Fin 32,Valid (chunkMask 5 9 j) := by decide

theorem cert_05_10 : ∀ j : Fin 32,Valid (chunkMask 5 10 j) := by decide

theorem cert_05_11 : ∀ j : Fin 32,Valid (chunkMask 5 11 j) := by decide

theorem cert_05_12 : ∀ j : Fin 32,Valid (chunkMask 5 12 j) := by decide

theorem cert_05_13 : ∀ j : Fin 32,Valid (chunkMask 5 13 j) := by decide

theorem cert_05_14 : ∀ j : Fin 32,Valid (chunkMask 5 14 j) := by decide

theorem cert_05_15 : ∀ j : Fin 32,Valid (chunkMask 5 15 j) := by decide

theorem checked_05 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 5 i j) := by
  fin_cases i <;> first | exact cert_05_00 | exact cert_05_01 | exact cert_05_02 | exact cert_05_03 | exact cert_05_04 | exact cert_05_05 | exact cert_05_06 | exact cert_05_07 | exact cert_05_08 | exact cert_05_09 | exact cert_05_10 | exact cert_05_11 | exact cert_05_12 | exact cert_05_13 | exact cert_05_14 | exact cert_05_15

end DagSix
