import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_36_00 : ∀ j : Fin 32,Valid (chunkMask 36 0 j) := by decide

theorem cert_36_01 : ∀ j : Fin 32,Valid (chunkMask 36 1 j) := by decide

theorem cert_36_02 : ∀ j : Fin 32,Valid (chunkMask 36 2 j) := by decide

theorem cert_36_03 : ∀ j : Fin 32,Valid (chunkMask 36 3 j) := by decide

theorem cert_36_04 : ∀ j : Fin 32,Valid (chunkMask 36 4 j) := by decide

theorem cert_36_05 : ∀ j : Fin 32,Valid (chunkMask 36 5 j) := by decide

theorem cert_36_06 : ∀ j : Fin 32,Valid (chunkMask 36 6 j) := by decide

theorem cert_36_07 : ∀ j : Fin 32,Valid (chunkMask 36 7 j) := by decide

theorem cert_36_08 : ∀ j : Fin 32,Valid (chunkMask 36 8 j) := by decide

theorem cert_36_09 : ∀ j : Fin 32,Valid (chunkMask 36 9 j) := by decide

theorem cert_36_10 : ∀ j : Fin 32,Valid (chunkMask 36 10 j) := by decide

theorem cert_36_11 : ∀ j : Fin 32,Valid (chunkMask 36 11 j) := by decide

theorem cert_36_12 : ∀ j : Fin 32,Valid (chunkMask 36 12 j) := by decide

theorem cert_36_13 : ∀ j : Fin 32,Valid (chunkMask 36 13 j) := by decide

theorem cert_36_14 : ∀ j : Fin 32,Valid (chunkMask 36 14 j) := by decide

theorem cert_36_15 : ∀ j : Fin 32,Valid (chunkMask 36 15 j) := by decide

theorem checked_36 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 36 i j) := by
  fin_cases i <;> first | exact cert_36_00 | exact cert_36_01 | exact cert_36_02 | exact cert_36_03 | exact cert_36_04 | exact cert_36_05 | exact cert_36_06 | exact cert_36_07 | exact cert_36_08 | exact cert_36_09 | exact cert_36_10 | exact cert_36_11 | exact cert_36_12 | exact cert_36_13 | exact cert_36_14 | exact cert_36_15

end DagSix
