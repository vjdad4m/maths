import DagFiveData

namespace DagFive

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem block40 : ∀ i : Fin 16, Valid (chunkMask 40 i) := by decide

theorem block41 : ∀ i : Fin 16, Valid (chunkMask 41 i) := by decide

theorem block42 : ∀ i : Fin 16, Valid (chunkMask 42 i) := by decide

theorem block43 : ∀ i : Fin 16, Valid (chunkMask 43 i) := by decide

theorem block44 : ∀ i : Fin 16, Valid (chunkMask 44 i) := by decide

theorem block45 : ∀ i : Fin 16, Valid (chunkMask 45 i) := by decide

theorem block46 : ∀ i : Fin 16, Valid (chunkMask 46 i) := by decide

theorem block47 : ∀ i : Fin 16, Valid (chunkMask 47 i) := by decide

end DagFive
