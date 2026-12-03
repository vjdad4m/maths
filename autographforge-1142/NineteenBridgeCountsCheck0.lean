import NineteenBridgeCountsData

namespace CubicAttachment.NineteenBridge
open Finset SimpleGraph
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem finds0 : ∀ a b : W,(model 0).Adj a b→
    pairs 0 (findPair 0 a b)=(a,b)∨pairs 0 (findPair 0 a b)=(b,a) := by decide
theorem pathCheck0 : ∀ i : Fin 28,
    ¬namedBridge 0 (pairs 0 i).1 (pairs 0 i).2 →
      (paths 0 i).head?=some (pairs 0 i).1 ∧
      (paths 0 i).getLast?=some (pairs 0 i).2 ∧
      (paths 0 i).IsChain (deleted 0 i).Adj := by decide
theorem finds1 : ∀ a b : W,(model 1).Adj a b→
    pairs 1 (findPair 1 a b)=(a,b)∨pairs 1 (findPair 1 a b)=(b,a) := by decide
theorem pathCheck1 : ∀ i : Fin 28,
    ¬namedBridge 1 (pairs 1 i).1 (pairs 1 i).2 →
      (paths 1 i).head?=some (pairs 1 i).1 ∧
      (paths 1 i).getLast?=some (pairs 1 i).2 ∧
      (paths 1 i).IsChain (deleted 1 i).Adj := by decide
theorem finds2 : ∀ a b : W,(model 2).Adj a b→
    pairs 2 (findPair 2 a b)=(a,b)∨pairs 2 (findPair 2 a b)=(b,a) := by decide
theorem pathCheck2 : ∀ i : Fin 28,
    ¬namedBridge 2 (pairs 2 i).1 (pairs 2 i).2 →
      (paths 2 i).head?=some (pairs 2 i).1 ∧
      (paths 2 i).getLast?=some (pairs 2 i).2 ∧
      (paths 2 i).IsChain (deleted 2 i).Adj := by decide
theorem finds3 : ∀ a b : W,(model 3).Adj a b→
    pairs 3 (findPair 3 a b)=(a,b)∨pairs 3 (findPair 3 a b)=(b,a) := by decide
theorem pathCheck3 : ∀ i : Fin 28,
    ¬namedBridge 3 (pairs 3 i).1 (pairs 3 i).2 →
      (paths 3 i).head?=some (pairs 3 i).1 ∧
      (paths 3 i).getLast?=some (pairs 3 i).2 ∧
      (paths 3 i).IsChain (deleted 3 i).Adj := by decide

end CubicAttachment.NineteenBridge
