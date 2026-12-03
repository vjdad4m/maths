import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_18_00 : ∀ j : Fin 32,Valid (chunkMask 18 0 j) := by decide

theorem cert_18_01 : ∀ j : Fin 32,Valid (chunkMask 18 1 j) := by decide

theorem cert_18_02 : ∀ j : Fin 32,Valid (chunkMask 18 2 j) := by decide

theorem cert_18_03 : ∀ j : Fin 32,Valid (chunkMask 18 3 j) := by decide

theorem cert_18_04 : ∀ j : Fin 32,Valid (chunkMask 18 4 j) := by decide

theorem cert_18_05 : ∀ j : Fin 32,Valid (chunkMask 18 5 j) := by decide

theorem cert_18_06 : ∀ j : Fin 32,Valid (chunkMask 18 6 j) := by decide

theorem cert_18_07 : ∀ j : Fin 32,Valid (chunkMask 18 7 j) := by decide

theorem cert_18_08 : ∀ j : Fin 32,Valid (chunkMask 18 8 j) := by decide

theorem cert_18_09 : ∀ j : Fin 32,Valid (chunkMask 18 9 j) := by decide

theorem cert_18_10 : ∀ j : Fin 32,Valid (chunkMask 18 10 j) := by decide

theorem cert_18_11 : ∀ j : Fin 32,Valid (chunkMask 18 11 j) := by decide

theorem cert_18_12 : ∀ j : Fin 32,Valid (chunkMask 18 12 j) := by decide

theorem cert_18_13 : ∀ j : Fin 32,Valid (chunkMask 18 13 j) := by decide

theorem cert_18_14 : ∀ j : Fin 32,Valid (chunkMask 18 14 j) := by decide

theorem cert_18_15 : ∀ j : Fin 32,Valid (chunkMask 18 15 j) := by decide

theorem checked_18 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 18 i j) := by
  fin_cases i <;> first | exact cert_18_00 | exact cert_18_01 | exact cert_18_02 | exact cert_18_03 | exact cert_18_04 | exact cert_18_05 | exact cert_18_06 | exact cert_18_07 | exact cert_18_08 | exact cert_18_09 | exact cert_18_10 | exact cert_18_11 | exact cert_18_12 | exact cert_18_13 | exact cert_18_14 | exact cert_18_15

end DagSix
