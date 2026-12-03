import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_38_00 : ∀ j : Fin 32,Valid (chunkMask 38 0 j) := by decide

theorem cert_38_01 : ∀ j : Fin 32,Valid (chunkMask 38 1 j) := by decide

theorem cert_38_02 : ∀ j : Fin 32,Valid (chunkMask 38 2 j) := by decide

theorem cert_38_03 : ∀ j : Fin 32,Valid (chunkMask 38 3 j) := by decide

theorem cert_38_04 : ∀ j : Fin 32,Valid (chunkMask 38 4 j) := by decide

theorem cert_38_05 : ∀ j : Fin 32,Valid (chunkMask 38 5 j) := by decide

theorem cert_38_06 : ∀ j : Fin 32,Valid (chunkMask 38 6 j) := by decide

theorem cert_38_07 : ∀ j : Fin 32,Valid (chunkMask 38 7 j) := by decide

theorem cert_38_08 : ∀ j : Fin 32,Valid (chunkMask 38 8 j) := by decide

theorem cert_38_09 : ∀ j : Fin 32,Valid (chunkMask 38 9 j) := by decide

theorem cert_38_10 : ∀ j : Fin 32,Valid (chunkMask 38 10 j) := by decide

theorem cert_38_11 : ∀ j : Fin 32,Valid (chunkMask 38 11 j) := by decide

theorem cert_38_12 : ∀ j : Fin 32,Valid (chunkMask 38 12 j) := by decide

theorem cert_38_13 : ∀ j : Fin 32,Valid (chunkMask 38 13 j) := by decide

theorem cert_38_14 : ∀ j : Fin 32,Valid (chunkMask 38 14 j) := by decide

theorem cert_38_15 : ∀ j : Fin 32,Valid (chunkMask 38 15 j) := by decide

theorem checked_38 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 38 i j) := by
  fin_cases i <;> first | exact cert_38_00 | exact cert_38_01 | exact cert_38_02 | exact cert_38_03 | exact cert_38_04 | exact cert_38_05 | exact cert_38_06 | exact cert_38_07 | exact cert_38_08 | exact cert_38_09 | exact cert_38_10 | exact cert_38_11 | exact cert_38_12 | exact cert_38_13 | exact cert_38_14 | exact cert_38_15

end DagSix
