import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_12_00 : ∀ j : Fin 32,Valid (chunkMask 12 0 j) := by decide

theorem cert_12_01 : ∀ j : Fin 32,Valid (chunkMask 12 1 j) := by decide

theorem cert_12_02 : ∀ j : Fin 32,Valid (chunkMask 12 2 j) := by decide

theorem cert_12_03 : ∀ j : Fin 32,Valid (chunkMask 12 3 j) := by decide

theorem cert_12_04 : ∀ j : Fin 32,Valid (chunkMask 12 4 j) := by decide

theorem cert_12_05 : ∀ j : Fin 32,Valid (chunkMask 12 5 j) := by decide

theorem cert_12_06 : ∀ j : Fin 32,Valid (chunkMask 12 6 j) := by decide

theorem cert_12_07 : ∀ j : Fin 32,Valid (chunkMask 12 7 j) := by decide

theorem cert_12_08 : ∀ j : Fin 32,Valid (chunkMask 12 8 j) := by decide

theorem cert_12_09 : ∀ j : Fin 32,Valid (chunkMask 12 9 j) := by decide

theorem cert_12_10 : ∀ j : Fin 32,Valid (chunkMask 12 10 j) := by decide

theorem cert_12_11 : ∀ j : Fin 32,Valid (chunkMask 12 11 j) := by decide

theorem cert_12_12 : ∀ j : Fin 32,Valid (chunkMask 12 12 j) := by decide

theorem cert_12_13 : ∀ j : Fin 32,Valid (chunkMask 12 13 j) := by decide

theorem cert_12_14 : ∀ j : Fin 32,Valid (chunkMask 12 14 j) := by decide

theorem cert_12_15 : ∀ j : Fin 32,Valid (chunkMask 12 15 j) := by decide

theorem checked_12 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 12 i j) := by
  fin_cases i <;> first | exact cert_12_00 | exact cert_12_01 | exact cert_12_02 | exact cert_12_03 | exact cert_12_04 | exact cert_12_05 | exact cert_12_06 | exact cert_12_07 | exact cert_12_08 | exact cert_12_09 | exact cert_12_10 | exact cert_12_11 | exact cert_12_12 | exact cert_12_13 | exact cert_12_14 | exact cert_12_15

end DagSix
