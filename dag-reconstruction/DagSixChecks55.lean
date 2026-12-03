import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_55_00 : ∀ j : Fin 32,Valid (chunkMask 55 0 j) := by decide

theorem cert_55_01 : ∀ j : Fin 32,Valid (chunkMask 55 1 j) := by decide

theorem cert_55_02 : ∀ j : Fin 32,Valid (chunkMask 55 2 j) := by decide

theorem cert_55_03 : ∀ j : Fin 32,Valid (chunkMask 55 3 j) := by decide

theorem cert_55_04 : ∀ j : Fin 32,Valid (chunkMask 55 4 j) := by decide

theorem cert_55_05 : ∀ j : Fin 32,Valid (chunkMask 55 5 j) := by decide

theorem cert_55_06 : ∀ j : Fin 32,Valid (chunkMask 55 6 j) := by decide

theorem cert_55_07 : ∀ j : Fin 32,Valid (chunkMask 55 7 j) := by decide

theorem cert_55_08 : ∀ j : Fin 32,Valid (chunkMask 55 8 j) := by decide

theorem cert_55_09 : ∀ j : Fin 32,Valid (chunkMask 55 9 j) := by decide

theorem cert_55_10 : ∀ j : Fin 32,Valid (chunkMask 55 10 j) := by decide

theorem cert_55_11 : ∀ j : Fin 32,Valid (chunkMask 55 11 j) := by decide

theorem cert_55_12 : ∀ j : Fin 32,Valid (chunkMask 55 12 j) := by decide

theorem cert_55_13 : ∀ j : Fin 32,Valid (chunkMask 55 13 j) := by decide

theorem cert_55_14 : ∀ j : Fin 32,Valid (chunkMask 55 14 j) := by decide

theorem cert_55_15 : ∀ j : Fin 32,Valid (chunkMask 55 15 j) := by decide

theorem checked_55 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 55 i j) := by
  fin_cases i <;> first | exact cert_55_00 | exact cert_55_01 | exact cert_55_02 | exact cert_55_03 | exact cert_55_04 | exact cert_55_05 | exact cert_55_06 | exact cert_55_07 | exact cert_55_08 | exact cert_55_09 | exact cert_55_10 | exact cert_55_11 | exact cert_55_12 | exact cert_55_13 | exact cert_55_14 | exact cert_55_15

end DagSix
