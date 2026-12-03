import NineteenBridgeCountsData

namespace CubicAttachment.NineteenBridge
open Finset SimpleGraph
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem finds24 : ∀ a b : W,(model 24).Adj a b→
    pairs 24 (findPair 24 a b)=(a,b)∨pairs 24 (findPair 24 a b)=(b,a) := by decide
theorem pathCheck24 : ∀ i : Fin 28,
    ¬namedBridge 24 (pairs 24 i).1 (pairs 24 i).2 →
      (paths 24 i).head?=some (pairs 24 i).1 ∧
      (paths 24 i).getLast?=some (pairs 24 i).2 ∧
      (paths 24 i).IsChain (deleted 24 i).Adj := by decide
theorem finds25 : ∀ a b : W,(model 25).Adj a b→
    pairs 25 (findPair 25 a b)=(a,b)∨pairs 25 (findPair 25 a b)=(b,a) := by decide
theorem pathCheck25 : ∀ i : Fin 28,
    ¬namedBridge 25 (pairs 25 i).1 (pairs 25 i).2 →
      (paths 25 i).head?=some (pairs 25 i).1 ∧
      (paths 25 i).getLast?=some (pairs 25 i).2 ∧
      (paths 25 i).IsChain (deleted 25 i).Adj := by decide
theorem finds26 : ∀ a b : W,(model 26).Adj a b→
    pairs 26 (findPair 26 a b)=(a,b)∨pairs 26 (findPair 26 a b)=(b,a) := by decide
theorem pathCheck26 : ∀ i : Fin 28,
    ¬namedBridge 26 (pairs 26 i).1 (pairs 26 i).2 →
      (paths 26 i).head?=some (pairs 26 i).1 ∧
      (paths 26 i).getLast?=some (pairs 26 i).2 ∧
      (paths 26 i).IsChain (deleted 26 i).Adj := by decide
theorem finds27 : ∀ a b : W,(model 27).Adj a b→
    pairs 27 (findPair 27 a b)=(a,b)∨pairs 27 (findPair 27 a b)=(b,a) := by decide
theorem pathCheck27 : ∀ i : Fin 28,
    ¬namedBridge 27 (pairs 27 i).1 (pairs 27 i).2 →
      (paths 27 i).head?=some (pairs 27 i).1 ∧
      (paths 27 i).getLast?=some (pairs 27 i).2 ∧
      (paths 27 i).IsChain (deleted 27 i).Adj := by decide

end CubicAttachment.NineteenBridge
