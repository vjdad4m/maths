import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_45_00 : ∀ j : Fin 32,Valid (chunkMask 45 0 j) := by decide

theorem cert_45_01 : ∀ j : Fin 32,Valid (chunkMask 45 1 j) := by decide

theorem cert_45_02 : ∀ j : Fin 32,Valid (chunkMask 45 2 j) := by decide

theorem cert_45_03 : ∀ j : Fin 32,Valid (chunkMask 45 3 j) := by decide

theorem cert_45_04 : ∀ j : Fin 32,Valid (chunkMask 45 4 j) := by decide

theorem cert_45_05 : ∀ j : Fin 32,Valid (chunkMask 45 5 j) := by decide

theorem cert_45_06 : ∀ j : Fin 32,Valid (chunkMask 45 6 j) := by decide

theorem cert_45_07 : ∀ j : Fin 32,Valid (chunkMask 45 7 j) := by decide

theorem cert_45_08 : ∀ j : Fin 32,Valid (chunkMask 45 8 j) := by decide

theorem cert_45_09 : ∀ j : Fin 32,Valid (chunkMask 45 9 j) := by decide

theorem cert_45_10 : ∀ j : Fin 32,Valid (chunkMask 45 10 j) := by decide

theorem cert_45_11 : ∀ j : Fin 32,Valid (chunkMask 45 11 j) := by decide

theorem cert_45_12 : ∀ j : Fin 32,Valid (chunkMask 45 12 j) := by decide

theorem cert_45_13 : ∀ j : Fin 32,Valid (chunkMask 45 13 j) := by decide

theorem cert_45_14 : ∀ j : Fin 32,Valid (chunkMask 45 14 j) := by decide

theorem cert_45_15 : ∀ j : Fin 32,Valid (chunkMask 45 15 j) := by decide

theorem checked_45 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 45 i j) := by
  fin_cases i <;> first | exact cert_45_00 | exact cert_45_01 | exact cert_45_02 | exact cert_45_03 | exact cert_45_04 | exact cert_45_05 | exact cert_45_06 | exact cert_45_07 | exact cert_45_08 | exact cert_45_09 | exact cert_45_10 | exact cert_45_11 | exact cert_45_12 | exact cert_45_13 | exact cert_45_14 | exact cert_45_15

end DagSix
