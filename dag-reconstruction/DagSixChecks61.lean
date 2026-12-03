import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_61_00 : ∀ j : Fin 32,Valid (chunkMask 61 0 j) := by decide

theorem cert_61_01 : ∀ j : Fin 32,Valid (chunkMask 61 1 j) := by decide

theorem cert_61_02 : ∀ j : Fin 32,Valid (chunkMask 61 2 j) := by decide

theorem cert_61_03 : ∀ j : Fin 32,Valid (chunkMask 61 3 j) := by decide

theorem cert_61_04 : ∀ j : Fin 32,Valid (chunkMask 61 4 j) := by decide

theorem cert_61_05 : ∀ j : Fin 32,Valid (chunkMask 61 5 j) := by decide

theorem cert_61_06 : ∀ j : Fin 32,Valid (chunkMask 61 6 j) := by decide

theorem cert_61_07 : ∀ j : Fin 32,Valid (chunkMask 61 7 j) := by decide

theorem cert_61_08 : ∀ j : Fin 32,Valid (chunkMask 61 8 j) := by decide

theorem cert_61_09 : ∀ j : Fin 32,Valid (chunkMask 61 9 j) := by decide

theorem cert_61_10 : ∀ j : Fin 32,Valid (chunkMask 61 10 j) := by decide

theorem cert_61_11 : ∀ j : Fin 32,Valid (chunkMask 61 11 j) := by decide

theorem cert_61_12 : ∀ j : Fin 32,Valid (chunkMask 61 12 j) := by decide

theorem cert_61_13 : ∀ j : Fin 32,Valid (chunkMask 61 13 j) := by decide

theorem cert_61_14 : ∀ j : Fin 32,Valid (chunkMask 61 14 j) := by decide

theorem cert_61_15 : ∀ j : Fin 32,Valid (chunkMask 61 15 j) := by decide

theorem checked_61 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 61 i j) := by
  fin_cases i <;> first | exact cert_61_00 | exact cert_61_01 | exact cert_61_02 | exact cert_61_03 | exact cert_61_04 | exact cert_61_05 | exact cert_61_06 | exact cert_61_07 | exact cert_61_08 | exact cert_61_09 | exact cert_61_10 | exact cert_61_11 | exact cert_61_12 | exact cert_61_13 | exact cert_61_14 | exact cert_61_15

end DagSix
