import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_27_00 : ∀ j : Fin 32,Valid (chunkMask 27 0 j) := by decide

theorem cert_27_01 : ∀ j : Fin 32,Valid (chunkMask 27 1 j) := by decide

theorem cert_27_02 : ∀ j : Fin 32,Valid (chunkMask 27 2 j) := by decide

theorem cert_27_03 : ∀ j : Fin 32,Valid (chunkMask 27 3 j) := by decide

theorem cert_27_04 : ∀ j : Fin 32,Valid (chunkMask 27 4 j) := by decide

theorem cert_27_05 : ∀ j : Fin 32,Valid (chunkMask 27 5 j) := by decide

theorem cert_27_06 : ∀ j : Fin 32,Valid (chunkMask 27 6 j) := by decide

theorem cert_27_07 : ∀ j : Fin 32,Valid (chunkMask 27 7 j) := by decide

theorem cert_27_08 : ∀ j : Fin 32,Valid (chunkMask 27 8 j) := by decide

theorem cert_27_09 : ∀ j : Fin 32,Valid (chunkMask 27 9 j) := by decide

theorem cert_27_10 : ∀ j : Fin 32,Valid (chunkMask 27 10 j) := by decide

theorem cert_27_11 : ∀ j : Fin 32,Valid (chunkMask 27 11 j) := by decide

theorem cert_27_12 : ∀ j : Fin 32,Valid (chunkMask 27 12 j) := by decide

theorem cert_27_13 : ∀ j : Fin 32,Valid (chunkMask 27 13 j) := by decide

theorem cert_27_14 : ∀ j : Fin 32,Valid (chunkMask 27 14 j) := by decide

theorem cert_27_15 : ∀ j : Fin 32,Valid (chunkMask 27 15 j) := by decide

theorem checked_27 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 27 i j) := by
  fin_cases i <;> first | exact cert_27_00 | exact cert_27_01 | exact cert_27_02 | exact cert_27_03 | exact cert_27_04 | exact cert_27_05 | exact cert_27_06 | exact cert_27_07 | exact cert_27_08 | exact cert_27_09 | exact cert_27_10 | exact cert_27_11 | exact cert_27_12 | exact cert_27_13 | exact cert_27_14 | exact cert_27_15

end DagSix
