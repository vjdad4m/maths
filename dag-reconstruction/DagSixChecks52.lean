import DagSixEval

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_52_00 : ∀ j : Fin 32,Valid (chunkMask 52 0 j) := by decide

theorem cert_52_01 : ∀ j : Fin 32,Valid (chunkMask 52 1 j) := by decide

theorem cert_52_02 : ∀ j : Fin 32,Valid (chunkMask 52 2 j) := by decide

theorem cert_52_03 : ∀ j : Fin 32,Valid (chunkMask 52 3 j) := by decide

theorem cert_52_04 : ∀ j : Fin 32,Valid (chunkMask 52 4 j) := by decide

theorem cert_52_05 : ∀ j : Fin 32,Valid (chunkMask 52 5 j) := by decide

theorem cert_52_06 : ∀ j : Fin 32,Valid (chunkMask 52 6 j) := by decide

theorem cert_52_07 : ∀ j : Fin 32,Valid (chunkMask 52 7 j) := by decide

theorem cert_52_08 : ∀ j : Fin 32,Valid (chunkMask 52 8 j) := by decide

theorem cert_52_09 : ∀ j : Fin 32,Valid (chunkMask 52 9 j) := by decide

theorem cert_52_10 : ∀ j : Fin 32,Valid (chunkMask 52 10 j) := by decide

theorem cert_52_11 : ∀ j : Fin 32,Valid (chunkMask 52 11 j) := by decide

theorem cert_52_12 : ∀ j : Fin 32,Valid (chunkMask 52 12 j) := by decide

theorem cert_52_13 : ∀ j : Fin 32,Valid (chunkMask 52 13 j) := by decide

theorem cert_52_14 : ∀ j : Fin 32,Valid (chunkMask 52 14 j) := by decide

theorem cert_52_15 : ∀ j : Fin 32,Valid (chunkMask 52 15 j) := by decide

theorem checked_52 (i : Fin 16) : ∀ j : Fin 32,Valid (chunkMask 52 i j) := by
  fin_cases i <;> first | exact cert_52_00 | exact cert_52_01 | exact cert_52_02 | exact cert_52_03 | exact cert_52_04 | exact cert_52_05 | exact cert_52_06 | exact cert_52_07 | exact cert_52_08 | exact cert_52_09 | exact cert_52_10 | exact cert_52_11 | exact cert_52_12 | exact cert_52_13 | exact cert_52_14 | exact cert_52_15

end DagSix
