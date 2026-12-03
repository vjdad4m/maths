import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_30_00 : ∀ j : Fin 32,Valid (chunkMask 30 0 j) := by decide

theorem cert_30_01 : ∀ j : Fin 32,Valid (chunkMask 30 1 j) := by decide

theorem cert_30_02 : ∀ j : Fin 32,Valid (chunkMask 30 2 j) := by decide

theorem cert_30_03 : ∀ j : Fin 32,Valid (chunkMask 30 3 j) := by decide

theorem cert_30_04 : ∀ j : Fin 32,Valid (chunkMask 30 4 j) := by decide

theorem cert_30_05 : ∀ j : Fin 32,Valid (chunkMask 30 5 j) := by decide

theorem cert_30_06 : ∀ j : Fin 32,Valid (chunkMask 30 6 j) := by decide

theorem cert_30_07 : ∀ j : Fin 32,Valid (chunkMask 30 7 j) := by decide

theorem cert_30_08 : ∀ j : Fin 32,Valid (chunkMask 30 8 j) := by decide

theorem cert_30_09 : ∀ j : Fin 32,Valid (chunkMask 30 9 j) := by decide

theorem cert_30_10 : ∀ j : Fin 32,Valid (chunkMask 30 10 j) := by decide

theorem cert_30_11 : ∀ j : Fin 32,Valid (chunkMask 30 11 j) := by decide

theorem cert_30_12 : ∀ j : Fin 32,Valid (chunkMask 30 12 j) := by decide

theorem cert_30_13 : ∀ j : Fin 32,Valid (chunkMask 30 13 j) := by decide

theorem cert_30_14 : ∀ j : Fin 32,Valid (chunkMask 30 14 j) := by decide

theorem cert_30_15 : ∀ j : Fin 32,Valid (chunkMask 30 15 j) := by decide

theorem checked_30 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 30 i j) := by
  fin_cases i <;> first | exact cert_30_00 | exact cert_30_01 | exact cert_30_02 | exact cert_30_03 | exact cert_30_04 | exact cert_30_05 | exact cert_30_06 | exact cert_30_07 | exact cert_30_08 | exact cert_30_09 | exact cert_30_10 | exact cert_30_11 | exact cert_30_12 | exact cert_30_13 | exact cert_30_14 | exact cert_30_15

end DagSix
