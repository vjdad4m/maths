import DagFiveData

namespace DagFive

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem block16 : ∀ i : Fin 16, Valid (chunkMask 16 i) := by decide

theorem block17 : ∀ i : Fin 16, Valid (chunkMask 17 i) := by decide

theorem block18 : ∀ i : Fin 16, Valid (chunkMask 18 i) := by decide

theorem block19 : ∀ i : Fin 16, Valid (chunkMask 19 i) := by decide

theorem block20 : ∀ i : Fin 16, Valid (chunkMask 20 i) := by decide

theorem block21 : ∀ i : Fin 16, Valid (chunkMask 21 i) := by decide

theorem block22 : ∀ i : Fin 16, Valid (chunkMask 22 i) := by decide

theorem block23 : ∀ i : Fin 16, Valid (chunkMask 23 i) := by decide

end DagFive
