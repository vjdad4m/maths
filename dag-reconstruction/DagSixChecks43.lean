import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_43_00 : ∀ j : Fin 32,Valid (chunkMask 43 0 j) := by decide

theorem cert_43_01 : ∀ j : Fin 32,Valid (chunkMask 43 1 j) := by decide

theorem cert_43_02 : ∀ j : Fin 32,Valid (chunkMask 43 2 j) := by decide

theorem cert_43_03 : ∀ j : Fin 32,Valid (chunkMask 43 3 j) := by decide

theorem cert_43_04 : ∀ j : Fin 32,Valid (chunkMask 43 4 j) := by decide

theorem cert_43_05 : ∀ j : Fin 32,Valid (chunkMask 43 5 j) := by decide

theorem cert_43_06 : ∀ j : Fin 32,Valid (chunkMask 43 6 j) := by decide

theorem cert_43_07 : ∀ j : Fin 32,Valid (chunkMask 43 7 j) := by decide

theorem cert_43_08 : ∀ j : Fin 32,Valid (chunkMask 43 8 j) := by decide

theorem cert_43_09 : ∀ j : Fin 32,Valid (chunkMask 43 9 j) := by decide

theorem cert_43_10 : ∀ j : Fin 32,Valid (chunkMask 43 10 j) := by decide

theorem cert_43_11 : ∀ j : Fin 32,Valid (chunkMask 43 11 j) := by decide

theorem cert_43_12 : ∀ j : Fin 32,Valid (chunkMask 43 12 j) := by decide

theorem cert_43_13 : ∀ j : Fin 32,Valid (chunkMask 43 13 j) := by decide

theorem cert_43_14 : ∀ j : Fin 32,Valid (chunkMask 43 14 j) := by decide

theorem cert_43_15 : ∀ j : Fin 32,Valid (chunkMask 43 15 j) := by decide

theorem checked_43 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 43 i j) := by
  fin_cases i <;> first | exact cert_43_00 | exact cert_43_01 | exact cert_43_02 | exact cert_43_03 | exact cert_43_04 | exact cert_43_05 | exact cert_43_06 | exact cert_43_07 | exact cert_43_08 | exact cert_43_09 | exact cert_43_10 | exact cert_43_11 | exact cert_43_12 | exact cert_43_13 | exact cert_43_14 | exact cert_43_15

end DagSix
