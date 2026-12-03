import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_62_00 : ∀ j : Fin 32,Valid (chunkMask 62 0 j) := by decide

theorem cert_62_01 : ∀ j : Fin 32,Valid (chunkMask 62 1 j) := by decide

theorem cert_62_02 : ∀ j : Fin 32,Valid (chunkMask 62 2 j) := by decide

theorem cert_62_03 : ∀ j : Fin 32,Valid (chunkMask 62 3 j) := by decide

theorem cert_62_04 : ∀ j : Fin 32,Valid (chunkMask 62 4 j) := by decide

theorem cert_62_05 : ∀ j : Fin 32,Valid (chunkMask 62 5 j) := by decide

theorem cert_62_06 : ∀ j : Fin 32,Valid (chunkMask 62 6 j) := by decide

theorem cert_62_07 : ∀ j : Fin 32,Valid (chunkMask 62 7 j) := by decide

theorem cert_62_08 : ∀ j : Fin 32,Valid (chunkMask 62 8 j) := by decide

theorem cert_62_09 : ∀ j : Fin 32,Valid (chunkMask 62 9 j) := by decide

theorem cert_62_10 : ∀ j : Fin 32,Valid (chunkMask 62 10 j) := by decide

theorem cert_62_11 : ∀ j : Fin 32,Valid (chunkMask 62 11 j) := by decide

theorem cert_62_12 : ∀ j : Fin 32,Valid (chunkMask 62 12 j) := by decide

theorem cert_62_13 : ∀ j : Fin 32,Valid (chunkMask 62 13 j) := by decide

theorem cert_62_14 : ∀ j : Fin 32,Valid (chunkMask 62 14 j) := by decide

theorem cert_62_15 : ∀ j : Fin 32,Valid (chunkMask 62 15 j) := by decide

theorem checked_62 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 62 i j) := by
  fin_cases i <;> first | exact cert_62_00 | exact cert_62_01 | exact cert_62_02 | exact cert_62_03 | exact cert_62_04 | exact cert_62_05 | exact cert_62_06 | exact cert_62_07 | exact cert_62_08 | exact cert_62_09 | exact cert_62_10 | exact cert_62_11 | exact cert_62_12 | exact cert_62_13 | exact cert_62_14 | exact cert_62_15

end DagSix
