import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_22_00 : ∀ j : Fin 32,Valid (chunkMask 22 0 j) := by decide

theorem cert_22_01 : ∀ j : Fin 32,Valid (chunkMask 22 1 j) := by decide

theorem cert_22_02 : ∀ j : Fin 32,Valid (chunkMask 22 2 j) := by decide

theorem cert_22_03 : ∀ j : Fin 32,Valid (chunkMask 22 3 j) := by decide

theorem cert_22_04 : ∀ j : Fin 32,Valid (chunkMask 22 4 j) := by decide

theorem cert_22_05 : ∀ j : Fin 32,Valid (chunkMask 22 5 j) := by decide

theorem cert_22_06 : ∀ j : Fin 32,Valid (chunkMask 22 6 j) := by decide

theorem cert_22_07 : ∀ j : Fin 32,Valid (chunkMask 22 7 j) := by decide

theorem cert_22_08 : ∀ j : Fin 32,Valid (chunkMask 22 8 j) := by decide

theorem cert_22_09 : ∀ j : Fin 32,Valid (chunkMask 22 9 j) := by decide

theorem cert_22_10 : ∀ j : Fin 32,Valid (chunkMask 22 10 j) := by decide

theorem cert_22_11 : ∀ j : Fin 32,Valid (chunkMask 22 11 j) := by decide

theorem cert_22_12 : ∀ j : Fin 32,Valid (chunkMask 22 12 j) := by decide

theorem cert_22_13 : ∀ j : Fin 32,Valid (chunkMask 22 13 j) := by decide

theorem cert_22_14 : ∀ j : Fin 32,Valid (chunkMask 22 14 j) := by decide

theorem cert_22_15 : ∀ j : Fin 32,Valid (chunkMask 22 15 j) := by decide

theorem checked_22 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 22 i j) := by
  fin_cases i <;> first | exact cert_22_00 | exact cert_22_01 | exact cert_22_02 | exact cert_22_03 | exact cert_22_04 | exact cert_22_05 | exact cert_22_06 | exact cert_22_07 | exact cert_22_08 | exact cert_22_09 | exact cert_22_10 | exact cert_22_11 | exact cert_22_12 | exact cert_22_13 | exact cert_22_14 | exact cert_22_15

end DagSix
