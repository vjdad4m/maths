import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_03_00 : ∀ j : Fin 32,Valid (chunkMask 3 0 j) := by decide

theorem cert_03_01 : ∀ j : Fin 32,Valid (chunkMask 3 1 j) := by decide

theorem cert_03_02 : ∀ j : Fin 32,Valid (chunkMask 3 2 j) := by decide

theorem cert_03_03 : ∀ j : Fin 32,Valid (chunkMask 3 3 j) := by decide

theorem cert_03_04 : ∀ j : Fin 32,Valid (chunkMask 3 4 j) := by decide

theorem cert_03_05 : ∀ j : Fin 32,Valid (chunkMask 3 5 j) := by decide

theorem cert_03_06 : ∀ j : Fin 32,Valid (chunkMask 3 6 j) := by decide

theorem cert_03_07 : ∀ j : Fin 32,Valid (chunkMask 3 7 j) := by decide

theorem cert_03_08 : ∀ j : Fin 32,Valid (chunkMask 3 8 j) := by decide

theorem cert_03_09 : ∀ j : Fin 32,Valid (chunkMask 3 9 j) := by decide

theorem cert_03_10 : ∀ j : Fin 32,Valid (chunkMask 3 10 j) := by decide

theorem cert_03_11 : ∀ j : Fin 32,Valid (chunkMask 3 11 j) := by decide

theorem cert_03_12 : ∀ j : Fin 32,Valid (chunkMask 3 12 j) := by decide

theorem cert_03_13 : ∀ j : Fin 32,Valid (chunkMask 3 13 j) := by decide

theorem cert_03_14 : ∀ j : Fin 32,Valid (chunkMask 3 14 j) := by decide

theorem cert_03_15 : ∀ j : Fin 32,Valid (chunkMask 3 15 j) := by decide

theorem checked_03 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 3 i j) := by
  fin_cases i <;> first | exact cert_03_00 | exact cert_03_01 | exact cert_03_02 | exact cert_03_03 | exact cert_03_04 | exact cert_03_05 | exact cert_03_06 | exact cert_03_07 | exact cert_03_08 | exact cert_03_09 | exact cert_03_10 | exact cert_03_11 | exact cert_03_12 | exact cert_03_13 | exact cert_03_14 | exact cert_03_15

end DagSix
