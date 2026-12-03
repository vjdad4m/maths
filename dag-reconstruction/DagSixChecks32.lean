import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_32_00 : ∀ j : Fin 32,Valid (chunkMask 32 0 j) := by decide

theorem cert_32_01 : ∀ j : Fin 32,Valid (chunkMask 32 1 j) := by decide

theorem cert_32_02 : ∀ j : Fin 32,Valid (chunkMask 32 2 j) := by decide

theorem cert_32_03 : ∀ j : Fin 32,Valid (chunkMask 32 3 j) := by decide

theorem cert_32_04 : ∀ j : Fin 32,Valid (chunkMask 32 4 j) := by decide

theorem cert_32_05 : ∀ j : Fin 32,Valid (chunkMask 32 5 j) := by decide

theorem cert_32_06 : ∀ j : Fin 32,Valid (chunkMask 32 6 j) := by decide

theorem cert_32_07 : ∀ j : Fin 32,Valid (chunkMask 32 7 j) := by decide

theorem cert_32_08 : ∀ j : Fin 32,Valid (chunkMask 32 8 j) := by decide

theorem cert_32_09 : ∀ j : Fin 32,Valid (chunkMask 32 9 j) := by decide

theorem cert_32_10 : ∀ j : Fin 32,Valid (chunkMask 32 10 j) := by decide

theorem cert_32_11 : ∀ j : Fin 32,Valid (chunkMask 32 11 j) := by decide

theorem cert_32_12 : ∀ j : Fin 32,Valid (chunkMask 32 12 j) := by decide

theorem cert_32_13 : ∀ j : Fin 32,Valid (chunkMask 32 13 j) := by decide

theorem cert_32_14 : ∀ j : Fin 32,Valid (chunkMask 32 14 j) := by decide

theorem cert_32_15 : ∀ j : Fin 32,Valid (chunkMask 32 15 j) := by decide

theorem checked_32 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 32 i j) := by
  fin_cases i <;> first | exact cert_32_00 | exact cert_32_01 | exact cert_32_02 | exact cert_32_03 | exact cert_32_04 | exact cert_32_05 | exact cert_32_06 | exact cert_32_07 | exact cert_32_08 | exact cert_32_09 | exact cert_32_10 | exact cert_32_11 | exact cert_32_12 | exact cert_32_13 | exact cert_32_14 | exact cert_32_15

end DagSix
