import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_14_00 : ∀ j : Fin 32,Valid (chunkMask 14 0 j) := by decide

theorem cert_14_01 : ∀ j : Fin 32,Valid (chunkMask 14 1 j) := by decide

theorem cert_14_02 : ∀ j : Fin 32,Valid (chunkMask 14 2 j) := by decide

theorem cert_14_03 : ∀ j : Fin 32,Valid (chunkMask 14 3 j) := by decide

theorem cert_14_04 : ∀ j : Fin 32,Valid (chunkMask 14 4 j) := by decide

theorem cert_14_05 : ∀ j : Fin 32,Valid (chunkMask 14 5 j) := by decide

theorem cert_14_06 : ∀ j : Fin 32,Valid (chunkMask 14 6 j) := by decide

theorem cert_14_07 : ∀ j : Fin 32,Valid (chunkMask 14 7 j) := by decide

theorem cert_14_08 : ∀ j : Fin 32,Valid (chunkMask 14 8 j) := by decide

theorem cert_14_09 : ∀ j : Fin 32,Valid (chunkMask 14 9 j) := by decide

theorem cert_14_10 : ∀ j : Fin 32,Valid (chunkMask 14 10 j) := by decide

theorem cert_14_11 : ∀ j : Fin 32,Valid (chunkMask 14 11 j) := by decide

theorem cert_14_12 : ∀ j : Fin 32,Valid (chunkMask 14 12 j) := by decide

theorem cert_14_13 : ∀ j : Fin 32,Valid (chunkMask 14 13 j) := by decide

theorem cert_14_14 : ∀ j : Fin 32,Valid (chunkMask 14 14 j) := by decide

theorem cert_14_15 : ∀ j : Fin 32,Valid (chunkMask 14 15 j) := by decide

theorem checked_14 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 14 i j) := by
  fin_cases i <;> first | exact cert_14_00 | exact cert_14_01 | exact cert_14_02 | exact cert_14_03 | exact cert_14_04 | exact cert_14_05 | exact cert_14_06 | exact cert_14_07 | exact cert_14_08 | exact cert_14_09 | exact cert_14_10 | exact cert_14_11 | exact cert_14_12 | exact cert_14_13 | exact cert_14_14 | exact cert_14_15

end DagSix
