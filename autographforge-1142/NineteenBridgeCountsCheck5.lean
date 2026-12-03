import NineteenBridgeCountsData

namespace CubicAttachment.NineteenBridge
open Finset SimpleGraph
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem finds20 : ∀ a b : W,(model 20).Adj a b→
    pairs 20 (findPair 20 a b)=(a,b)∨pairs 20 (findPair 20 a b)=(b,a) := by decide
theorem pathCheck20 : ∀ i : Fin 28,
    ¬namedBridge 20 (pairs 20 i).1 (pairs 20 i).2 →
      (paths 20 i).head?=some (pairs 20 i).1 ∧
      (paths 20 i).getLast?=some (pairs 20 i).2 ∧
      (paths 20 i).IsChain (deleted 20 i).Adj := by decide
theorem finds21 : ∀ a b : W,(model 21).Adj a b→
    pairs 21 (findPair 21 a b)=(a,b)∨pairs 21 (findPair 21 a b)=(b,a) := by decide
theorem pathCheck21 : ∀ i : Fin 28,
    ¬namedBridge 21 (pairs 21 i).1 (pairs 21 i).2 →
      (paths 21 i).head?=some (pairs 21 i).1 ∧
      (paths 21 i).getLast?=some (pairs 21 i).2 ∧
      (paths 21 i).IsChain (deleted 21 i).Adj := by decide
theorem finds22 : ∀ a b : W,(model 22).Adj a b→
    pairs 22 (findPair 22 a b)=(a,b)∨pairs 22 (findPair 22 a b)=(b,a) := by decide
theorem pathCheck22 : ∀ i : Fin 28,
    ¬namedBridge 22 (pairs 22 i).1 (pairs 22 i).2 →
      (paths 22 i).head?=some (pairs 22 i).1 ∧
      (paths 22 i).getLast?=some (pairs 22 i).2 ∧
      (paths 22 i).IsChain (deleted 22 i).Adj := by decide
theorem finds23 : ∀ a b : W,(model 23).Adj a b→
    pairs 23 (findPair 23 a b)=(a,b)∨pairs 23 (findPair 23 a b)=(b,a) := by decide
theorem pathCheck23 : ∀ i : Fin 28,
    ¬namedBridge 23 (pairs 23 i).1 (pairs 23 i).2 →
      (paths 23 i).head?=some (pairs 23 i).1 ∧
      (paths 23 i).getLast?=some (pairs 23 i).2 ∧
      (paths 23 i).IsChain (deleted 23 i).Adj := by decide

end CubicAttachment.NineteenBridge
