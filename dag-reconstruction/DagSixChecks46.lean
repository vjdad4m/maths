import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_46_00 : ∀ j : Fin 32,Valid (chunkMask 46 0 j) := by decide

theorem cert_46_01 : ∀ j : Fin 32,Valid (chunkMask 46 1 j) := by decide

theorem cert_46_02 : ∀ j : Fin 32,Valid (chunkMask 46 2 j) := by decide

theorem cert_46_03 : ∀ j : Fin 32,Valid (chunkMask 46 3 j) := by decide

theorem cert_46_04 : ∀ j : Fin 32,Valid (chunkMask 46 4 j) := by decide

theorem cert_46_05 : ∀ j : Fin 32,Valid (chunkMask 46 5 j) := by decide

theorem cert_46_06 : ∀ j : Fin 32,Valid (chunkMask 46 6 j) := by decide

theorem cert_46_07 : ∀ j : Fin 32,Valid (chunkMask 46 7 j) := by decide

theorem cert_46_08 : ∀ j : Fin 32,Valid (chunkMask 46 8 j) := by decide

theorem cert_46_09 : ∀ j : Fin 32,Valid (chunkMask 46 9 j) := by decide

theorem cert_46_10 : ∀ j : Fin 32,Valid (chunkMask 46 10 j) := by decide

theorem cert_46_11 : ∀ j : Fin 32,Valid (chunkMask 46 11 j) := by decide

theorem cert_46_12 : ∀ j : Fin 32,Valid (chunkMask 46 12 j) := by decide

theorem cert_46_13 : ∀ j : Fin 32,Valid (chunkMask 46 13 j) := by decide

theorem cert_46_14 : ∀ j : Fin 32,Valid (chunkMask 46 14 j) := by decide

theorem cert_46_15 : ∀ j : Fin 32,Valid (chunkMask 46 15 j) := by decide

theorem checked_46 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 46 i j) := by
  fin_cases i <;> first | exact cert_46_00 | exact cert_46_01 | exact cert_46_02 | exact cert_46_03 | exact cert_46_04 | exact cert_46_05 | exact cert_46_06 | exact cert_46_07 | exact cert_46_08 | exact cert_46_09 | exact cert_46_10 | exact cert_46_11 | exact cert_46_12 | exact cert_46_13 | exact cert_46_14 | exact cert_46_15

end DagSix
