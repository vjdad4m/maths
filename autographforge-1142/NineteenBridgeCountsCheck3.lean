import NineteenBridgeCountsData

namespace CubicAttachment.NineteenBridge
open Finset SimpleGraph
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem finds12 : ∀ a b : W,(model 12).Adj a b→
    pairs 12 (findPair 12 a b)=(a,b)∨pairs 12 (findPair 12 a b)=(b,a) := by decide
theorem pathCheck12 : ∀ i : Fin 28,
    ¬namedBridge 12 (pairs 12 i).1 (pairs 12 i).2 →
      (paths 12 i).head?=some (pairs 12 i).1 ∧
      (paths 12 i).getLast?=some (pairs 12 i).2 ∧
      (paths 12 i).IsChain (deleted 12 i).Adj := by decide
theorem finds13 : ∀ a b : W,(model 13).Adj a b→
    pairs 13 (findPair 13 a b)=(a,b)∨pairs 13 (findPair 13 a b)=(b,a) := by decide
theorem pathCheck13 : ∀ i : Fin 28,
    ¬namedBridge 13 (pairs 13 i).1 (pairs 13 i).2 →
      (paths 13 i).head?=some (pairs 13 i).1 ∧
      (paths 13 i).getLast?=some (pairs 13 i).2 ∧
      (paths 13 i).IsChain (deleted 13 i).Adj := by decide
theorem finds14 : ∀ a b : W,(model 14).Adj a b→
    pairs 14 (findPair 14 a b)=(a,b)∨pairs 14 (findPair 14 a b)=(b,a) := by decide
theorem pathCheck14 : ∀ i : Fin 28,
    ¬namedBridge 14 (pairs 14 i).1 (pairs 14 i).2 →
      (paths 14 i).head?=some (pairs 14 i).1 ∧
      (paths 14 i).getLast?=some (pairs 14 i).2 ∧
      (paths 14 i).IsChain (deleted 14 i).Adj := by decide
theorem finds15 : ∀ a b : W,(model 15).Adj a b→
    pairs 15 (findPair 15 a b)=(a,b)∨pairs 15 (findPair 15 a b)=(b,a) := by decide
theorem pathCheck15 : ∀ i : Fin 28,
    ¬namedBridge 15 (pairs 15 i).1 (pairs 15 i).2 →
      (paths 15 i).head?=some (pairs 15 i).1 ∧
      (paths 15 i).getLast?=some (pairs 15 i).2 ∧
      (paths 15 i).IsChain (deleted 15 i).Adj := by decide

end CubicAttachment.NineteenBridge
