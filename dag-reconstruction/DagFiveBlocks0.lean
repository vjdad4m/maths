import DagFiveData

namespace DagFive

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem block00 : ∀ i : Fin 16, Valid (chunkMask 0 i) := by decide

theorem block01 : ∀ i : Fin 16, Valid (chunkMask 1 i) := by decide

theorem block02 : ∀ i : Fin 16, Valid (chunkMask 2 i) := by decide

theorem block03 : ∀ i : Fin 16, Valid (chunkMask 3 i) := by decide

theorem block04 : ∀ i : Fin 16, Valid (chunkMask 4 i) := by decide

theorem block05 : ∀ i : Fin 16, Valid (chunkMask 5 i) := by decide

theorem block06 : ∀ i : Fin 16, Valid (chunkMask 6 i) := by decide

theorem block07 : ∀ i : Fin 16, Valid (chunkMask 7 i) := by decide

end DagFive
