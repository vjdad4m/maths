import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_07_00 : ∀ j : Fin 32,Valid (chunkMask 7 0 j) := by decide

theorem cert_07_01 : ∀ j : Fin 32,Valid (chunkMask 7 1 j) := by decide

theorem cert_07_02 : ∀ j : Fin 32,Valid (chunkMask 7 2 j) := by decide

theorem cert_07_03 : ∀ j : Fin 32,Valid (chunkMask 7 3 j) := by decide

theorem cert_07_04 : ∀ j : Fin 32,Valid (chunkMask 7 4 j) := by decide

theorem cert_07_05 : ∀ j : Fin 32,Valid (chunkMask 7 5 j) := by decide

theorem cert_07_06 : ∀ j : Fin 32,Valid (chunkMask 7 6 j) := by decide

theorem cert_07_07 : ∀ j : Fin 32,Valid (chunkMask 7 7 j) := by decide

theorem cert_07_08 : ∀ j : Fin 32,Valid (chunkMask 7 8 j) := by decide

theorem cert_07_09 : ∀ j : Fin 32,Valid (chunkMask 7 9 j) := by decide

theorem cert_07_10 : ∀ j : Fin 32,Valid (chunkMask 7 10 j) := by decide

theorem cert_07_11 : ∀ j : Fin 32,Valid (chunkMask 7 11 j) := by decide

theorem cert_07_12 : ∀ j : Fin 32,Valid (chunkMask 7 12 j) := by decide

theorem cert_07_13 : ∀ j : Fin 32,Valid (chunkMask 7 13 j) := by decide

theorem cert_07_14 : ∀ j : Fin 32,Valid (chunkMask 7 14 j) := by decide

theorem cert_07_15 : ∀ j : Fin 32,Valid (chunkMask 7 15 j) := by decide

theorem checked_07 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 7 i j) := by
  fin_cases i <;> first | exact cert_07_00 | exact cert_07_01 | exact cert_07_02 | exact cert_07_03 | exact cert_07_04 | exact cert_07_05 | exact cert_07_06 | exact cert_07_07 | exact cert_07_08 | exact cert_07_09 | exact cert_07_10 | exact cert_07_11 | exact cert_07_12 | exact cert_07_13 | exact cert_07_14 | exact cert_07_15

end DagSix
