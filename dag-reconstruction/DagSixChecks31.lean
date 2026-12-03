import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_31_00 : ∀ j : Fin 32,Valid (chunkMask 31 0 j) := by decide

theorem cert_31_01 : ∀ j : Fin 32,Valid (chunkMask 31 1 j) := by decide

theorem cert_31_02 : ∀ j : Fin 32,Valid (chunkMask 31 2 j) := by decide

theorem cert_31_03 : ∀ j : Fin 32,Valid (chunkMask 31 3 j) := by decide

theorem cert_31_04 : ∀ j : Fin 32,Valid (chunkMask 31 4 j) := by decide

theorem cert_31_05 : ∀ j : Fin 32,Valid (chunkMask 31 5 j) := by decide

theorem cert_31_06 : ∀ j : Fin 32,Valid (chunkMask 31 6 j) := by decide

theorem cert_31_07 : ∀ j : Fin 32,Valid (chunkMask 31 7 j) := by decide

theorem cert_31_08 : ∀ j : Fin 32,Valid (chunkMask 31 8 j) := by decide

theorem cert_31_09 : ∀ j : Fin 32,Valid (chunkMask 31 9 j) := by decide

theorem cert_31_10 : ∀ j : Fin 32,Valid (chunkMask 31 10 j) := by decide

theorem cert_31_11 : ∀ j : Fin 32,Valid (chunkMask 31 11 j) := by decide

theorem cert_31_12 : ∀ j : Fin 32,Valid (chunkMask 31 12 j) := by decide

theorem cert_31_13 : ∀ j : Fin 32,Valid (chunkMask 31 13 j) := by decide

theorem cert_31_14 : ∀ j : Fin 32,Valid (chunkMask 31 14 j) := by decide

theorem cert_31_15 : ∀ j : Fin 32,Valid (chunkMask 31 15 j) := by decide

theorem checked_31 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 31 i j) := by
  fin_cases i <;> first | exact cert_31_00 | exact cert_31_01 | exact cert_31_02 | exact cert_31_03 | exact cert_31_04 | exact cert_31_05 | exact cert_31_06 | exact cert_31_07 | exact cert_31_08 | exact cert_31_09 | exact cert_31_10 | exact cert_31_11 | exact cert_31_12 | exact cert_31_13 | exact cert_31_14 | exact cert_31_15

end DagSix
