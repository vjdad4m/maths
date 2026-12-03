import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_51_00 : ∀ j : Fin 32,Valid (chunkMask 51 0 j) := by decide

theorem cert_51_01 : ∀ j : Fin 32,Valid (chunkMask 51 1 j) := by decide

theorem cert_51_02 : ∀ j : Fin 32,Valid (chunkMask 51 2 j) := by decide

theorem cert_51_03 : ∀ j : Fin 32,Valid (chunkMask 51 3 j) := by decide

theorem cert_51_04 : ∀ j : Fin 32,Valid (chunkMask 51 4 j) := by decide

theorem cert_51_05 : ∀ j : Fin 32,Valid (chunkMask 51 5 j) := by decide

theorem cert_51_06 : ∀ j : Fin 32,Valid (chunkMask 51 6 j) := by decide

theorem cert_51_07 : ∀ j : Fin 32,Valid (chunkMask 51 7 j) := by decide

theorem cert_51_08 : ∀ j : Fin 32,Valid (chunkMask 51 8 j) := by decide

theorem cert_51_09 : ∀ j : Fin 32,Valid (chunkMask 51 9 j) := by decide

theorem cert_51_10 : ∀ j : Fin 32,Valid (chunkMask 51 10 j) := by decide

theorem cert_51_11 : ∀ j : Fin 32,Valid (chunkMask 51 11 j) := by decide

theorem cert_51_12 : ∀ j : Fin 32,Valid (chunkMask 51 12 j) := by decide

theorem cert_51_13 : ∀ j : Fin 32,Valid (chunkMask 51 13 j) := by decide

theorem cert_51_14 : ∀ j : Fin 32,Valid (chunkMask 51 14 j) := by decide

theorem cert_51_15 : ∀ j : Fin 32,Valid (chunkMask 51 15 j) := by decide

theorem checked_51 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 51 i j) := by
  fin_cases i <;> first | exact cert_51_00 | exact cert_51_01 | exact cert_51_02 | exact cert_51_03 | exact cert_51_04 | exact cert_51_05 | exact cert_51_06 | exact cert_51_07 | exact cert_51_08 | exact cert_51_09 | exact cert_51_10 | exact cert_51_11 | exact cert_51_12 | exact cert_51_13 | exact cert_51_14 | exact cert_51_15

end DagSix
