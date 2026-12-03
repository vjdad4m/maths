import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_11_00 : ∀ j : Fin 32,Valid (chunkMask 11 0 j) := by decide

theorem cert_11_01 : ∀ j : Fin 32,Valid (chunkMask 11 1 j) := by decide

theorem cert_11_02 : ∀ j : Fin 32,Valid (chunkMask 11 2 j) := by decide

theorem cert_11_03 : ∀ j : Fin 32,Valid (chunkMask 11 3 j) := by decide

theorem cert_11_04 : ∀ j : Fin 32,Valid (chunkMask 11 4 j) := by decide

theorem cert_11_05 : ∀ j : Fin 32,Valid (chunkMask 11 5 j) := by decide

theorem cert_11_06 : ∀ j : Fin 32,Valid (chunkMask 11 6 j) := by decide

theorem cert_11_07 : ∀ j : Fin 32,Valid (chunkMask 11 7 j) := by decide

theorem cert_11_08 : ∀ j : Fin 32,Valid (chunkMask 11 8 j) := by decide

theorem cert_11_09 : ∀ j : Fin 32,Valid (chunkMask 11 9 j) := by decide

theorem cert_11_10 : ∀ j : Fin 32,Valid (chunkMask 11 10 j) := by decide

theorem cert_11_11 : ∀ j : Fin 32,Valid (chunkMask 11 11 j) := by decide

theorem cert_11_12 : ∀ j : Fin 32,Valid (chunkMask 11 12 j) := by decide

theorem cert_11_13 : ∀ j : Fin 32,Valid (chunkMask 11 13 j) := by decide

theorem cert_11_14 : ∀ j : Fin 32,Valid (chunkMask 11 14 j) := by decide

theorem cert_11_15 : ∀ j : Fin 32,Valid (chunkMask 11 15 j) := by decide

theorem checked_11 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 11 i j) := by
  fin_cases i <;> first | exact cert_11_00 | exact cert_11_01 | exact cert_11_02 | exact cert_11_03 | exact cert_11_04 | exact cert_11_05 | exact cert_11_06 | exact cert_11_07 | exact cert_11_08 | exact cert_11_09 | exact cert_11_10 | exact cert_11_11 | exact cert_11_12 | exact cert_11_13 | exact cert_11_14 | exact cert_11_15

end DagSix
