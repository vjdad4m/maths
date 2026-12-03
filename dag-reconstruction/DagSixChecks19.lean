import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_19_00 : ∀ j : Fin 32,Valid (chunkMask 19 0 j) := by decide

theorem cert_19_01 : ∀ j : Fin 32,Valid (chunkMask 19 1 j) := by decide

theorem cert_19_02 : ∀ j : Fin 32,Valid (chunkMask 19 2 j) := by decide

theorem cert_19_03 : ∀ j : Fin 32,Valid (chunkMask 19 3 j) := by decide

theorem cert_19_04 : ∀ j : Fin 32,Valid (chunkMask 19 4 j) := by decide

theorem cert_19_05 : ∀ j : Fin 32,Valid (chunkMask 19 5 j) := by decide

theorem cert_19_06 : ∀ j : Fin 32,Valid (chunkMask 19 6 j) := by decide

theorem cert_19_07 : ∀ j : Fin 32,Valid (chunkMask 19 7 j) := by decide

theorem cert_19_08 : ∀ j : Fin 32,Valid (chunkMask 19 8 j) := by decide

theorem cert_19_09 : ∀ j : Fin 32,Valid (chunkMask 19 9 j) := by decide

theorem cert_19_10 : ∀ j : Fin 32,Valid (chunkMask 19 10 j) := by decide

theorem cert_19_11 : ∀ j : Fin 32,Valid (chunkMask 19 11 j) := by decide

theorem cert_19_12 : ∀ j : Fin 32,Valid (chunkMask 19 12 j) := by decide

theorem cert_19_13 : ∀ j : Fin 32,Valid (chunkMask 19 13 j) := by decide

theorem cert_19_14 : ∀ j : Fin 32,Valid (chunkMask 19 14 j) := by decide

theorem cert_19_15 : ∀ j : Fin 32,Valid (chunkMask 19 15 j) := by decide

theorem checked_19 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 19 i j) := by
  fin_cases i <;> first | exact cert_19_00 | exact cert_19_01 | exact cert_19_02 | exact cert_19_03 | exact cert_19_04 | exact cert_19_05 | exact cert_19_06 | exact cert_19_07 | exact cert_19_08 | exact cert_19_09 | exact cert_19_10 | exact cert_19_11 | exact cert_19_12 | exact cert_19_13 | exact cert_19_14 | exact cert_19_15

end DagSix
