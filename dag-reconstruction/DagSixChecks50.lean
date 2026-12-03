import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_50_00 : ∀ j : Fin 32,Valid (chunkMask 50 0 j) := by decide

theorem cert_50_01 : ∀ j : Fin 32,Valid (chunkMask 50 1 j) := by decide

theorem cert_50_02 : ∀ j : Fin 32,Valid (chunkMask 50 2 j) := by decide

theorem cert_50_03 : ∀ j : Fin 32,Valid (chunkMask 50 3 j) := by decide

theorem cert_50_04 : ∀ j : Fin 32,Valid (chunkMask 50 4 j) := by decide

theorem cert_50_05 : ∀ j : Fin 32,Valid (chunkMask 50 5 j) := by decide

theorem cert_50_06 : ∀ j : Fin 32,Valid (chunkMask 50 6 j) := by decide

theorem cert_50_07 : ∀ j : Fin 32,Valid (chunkMask 50 7 j) := by decide

theorem cert_50_08 : ∀ j : Fin 32,Valid (chunkMask 50 8 j) := by decide

theorem cert_50_09 : ∀ j : Fin 32,Valid (chunkMask 50 9 j) := by decide

theorem cert_50_10 : ∀ j : Fin 32,Valid (chunkMask 50 10 j) := by decide

theorem cert_50_11 : ∀ j : Fin 32,Valid (chunkMask 50 11 j) := by decide

theorem cert_50_12 : ∀ j : Fin 32,Valid (chunkMask 50 12 j) := by decide

theorem cert_50_13 : ∀ j : Fin 32,Valid (chunkMask 50 13 j) := by decide

theorem cert_50_14 : ∀ j : Fin 32,Valid (chunkMask 50 14 j) := by decide

theorem cert_50_15 : ∀ j : Fin 32,Valid (chunkMask 50 15 j) := by decide

theorem checked_50 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 50 i j) := by
  fin_cases i <;> first | exact cert_50_00 | exact cert_50_01 | exact cert_50_02 | exact cert_50_03 | exact cert_50_04 | exact cert_50_05 | exact cert_50_06 | exact cert_50_07 | exact cert_50_08 | exact cert_50_09 | exact cert_50_10 | exact cert_50_11 | exact cert_50_12 | exact cert_50_13 | exact cert_50_14 | exact cert_50_15

end DagSix
