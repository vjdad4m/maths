import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_37_00 : ∀ j : Fin 32,Valid (chunkMask 37 0 j) := by decide

theorem cert_37_01 : ∀ j : Fin 32,Valid (chunkMask 37 1 j) := by decide

theorem cert_37_02 : ∀ j : Fin 32,Valid (chunkMask 37 2 j) := by decide

theorem cert_37_03 : ∀ j : Fin 32,Valid (chunkMask 37 3 j) := by decide

theorem cert_37_04 : ∀ j : Fin 32,Valid (chunkMask 37 4 j) := by decide

theorem cert_37_05 : ∀ j : Fin 32,Valid (chunkMask 37 5 j) := by decide

theorem cert_37_06 : ∀ j : Fin 32,Valid (chunkMask 37 6 j) := by decide

theorem cert_37_07 : ∀ j : Fin 32,Valid (chunkMask 37 7 j) := by decide

theorem cert_37_08 : ∀ j : Fin 32,Valid (chunkMask 37 8 j) := by decide

theorem cert_37_09 : ∀ j : Fin 32,Valid (chunkMask 37 9 j) := by decide

theorem cert_37_10 : ∀ j : Fin 32,Valid (chunkMask 37 10 j) := by decide

theorem cert_37_11 : ∀ j : Fin 32,Valid (chunkMask 37 11 j) := by decide

theorem cert_37_12 : ∀ j : Fin 32,Valid (chunkMask 37 12 j) := by decide

theorem cert_37_13 : ∀ j : Fin 32,Valid (chunkMask 37 13 j) := by decide

theorem cert_37_14 : ∀ j : Fin 32,Valid (chunkMask 37 14 j) := by decide

theorem cert_37_15 : ∀ j : Fin 32,Valid (chunkMask 37 15 j) := by decide

theorem checked_37 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 37 i j) := by
  fin_cases i <;> first | exact cert_37_00 | exact cert_37_01 | exact cert_37_02 | exact cert_37_03 | exact cert_37_04 | exact cert_37_05 | exact cert_37_06 | exact cert_37_07 | exact cert_37_08 | exact cert_37_09 | exact cert_37_10 | exact cert_37_11 | exact cert_37_12 | exact cert_37_13 | exact cert_37_14 | exact cert_37_15

end DagSix
