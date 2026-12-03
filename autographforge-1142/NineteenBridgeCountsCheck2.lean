import NineteenBridgeCountsData

namespace CubicAttachment.NineteenBridge
open Finset SimpleGraph
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem finds8 : ∀ a b : W,(model 8).Adj a b→
    pairs 8 (findPair 8 a b)=(a,b)∨pairs 8 (findPair 8 a b)=(b,a) := by decide
theorem pathCheck8 : ∀ i : Fin 28,
    ¬namedBridge 8 (pairs 8 i).1 (pairs 8 i).2 →
      (paths 8 i).head?=some (pairs 8 i).1 ∧
      (paths 8 i).getLast?=some (pairs 8 i).2 ∧
      (paths 8 i).IsChain (deleted 8 i).Adj := by decide
theorem finds9 : ∀ a b : W,(model 9).Adj a b→
    pairs 9 (findPair 9 a b)=(a,b)∨pairs 9 (findPair 9 a b)=(b,a) := by decide
theorem pathCheck9 : ∀ i : Fin 28,
    ¬namedBridge 9 (pairs 9 i).1 (pairs 9 i).2 →
      (paths 9 i).head?=some (pairs 9 i).1 ∧
      (paths 9 i).getLast?=some (pairs 9 i).2 ∧
      (paths 9 i).IsChain (deleted 9 i).Adj := by decide
theorem finds10 : ∀ a b : W,(model 10).Adj a b→
    pairs 10 (findPair 10 a b)=(a,b)∨pairs 10 (findPair 10 a b)=(b,a) := by decide
theorem pathCheck10 : ∀ i : Fin 28,
    ¬namedBridge 10 (pairs 10 i).1 (pairs 10 i).2 →
      (paths 10 i).head?=some (pairs 10 i).1 ∧
      (paths 10 i).getLast?=some (pairs 10 i).2 ∧
      (paths 10 i).IsChain (deleted 10 i).Adj := by decide
theorem finds11 : ∀ a b : W,(model 11).Adj a b→
    pairs 11 (findPair 11 a b)=(a,b)∨pairs 11 (findPair 11 a b)=(b,a) := by decide
theorem pathCheck11 : ∀ i : Fin 28,
    ¬namedBridge 11 (pairs 11 i).1 (pairs 11 i).2 →
      (paths 11 i).head?=some (pairs 11 i).1 ∧
      (paths 11 i).getLast?=some (pairs 11 i).2 ∧
      (paths 11 i).IsChain (deleted 11 i).Adj := by decide

end CubicAttachment.NineteenBridge
