import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_40_00 : ∀ j : Fin 32,Valid (chunkMask 40 0 j) := by decide

theorem cert_40_01 : ∀ j : Fin 32,Valid (chunkMask 40 1 j) := by decide

theorem cert_40_02 : ∀ j : Fin 32,Valid (chunkMask 40 2 j) := by decide

theorem cert_40_03 : ∀ j : Fin 32,Valid (chunkMask 40 3 j) := by decide

theorem cert_40_04 : ∀ j : Fin 32,Valid (chunkMask 40 4 j) := by decide

theorem cert_40_05 : ∀ j : Fin 32,Valid (chunkMask 40 5 j) := by decide

theorem cert_40_06 : ∀ j : Fin 32,Valid (chunkMask 40 6 j) := by decide

theorem cert_40_07 : ∀ j : Fin 32,Valid (chunkMask 40 7 j) := by decide

theorem cert_40_08 : ∀ j : Fin 32,Valid (chunkMask 40 8 j) := by decide

theorem cert_40_09 : ∀ j : Fin 32,Valid (chunkMask 40 9 j) := by decide

theorem cert_40_10 : ∀ j : Fin 32,Valid (chunkMask 40 10 j) := by decide

theorem cert_40_11 : ∀ j : Fin 32,Valid (chunkMask 40 11 j) := by decide

theorem cert_40_12 : ∀ j : Fin 32,Valid (chunkMask 40 12 j) := by decide

theorem cert_40_13 : ∀ j : Fin 32,Valid (chunkMask 40 13 j) := by decide

theorem cert_40_14 : ∀ j : Fin 32,Valid (chunkMask 40 14 j) := by decide

theorem cert_40_15 : ∀ j : Fin 32,Valid (chunkMask 40 15 j) := by decide

theorem checked_40 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 40 i j) := by
  fin_cases i <;> first | exact cert_40_00 | exact cert_40_01 | exact cert_40_02 | exact cert_40_03 | exact cert_40_04 | exact cert_40_05 | exact cert_40_06 | exact cert_40_07 | exact cert_40_08 | exact cert_40_09 | exact cert_40_10 | exact cert_40_11 | exact cert_40_12 | exact cert_40_13 | exact cert_40_14 | exact cert_40_15

end DagSix
