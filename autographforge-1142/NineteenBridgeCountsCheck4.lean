import NineteenBridgeCountsData

namespace CubicAttachment.NineteenBridge
open Finset SimpleGraph
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem finds16 : ∀ a b : W,(model 16).Adj a b→
    pairs 16 (findPair 16 a b)=(a,b)∨pairs 16 (findPair 16 a b)=(b,a) := by decide
theorem pathCheck16 : ∀ i : Fin 28,
    ¬namedBridge 16 (pairs 16 i).1 (pairs 16 i).2 →
      (paths 16 i).head?=some (pairs 16 i).1 ∧
      (paths 16 i).getLast?=some (pairs 16 i).2 ∧
      (paths 16 i).IsChain (deleted 16 i).Adj := by decide
theorem finds17 : ∀ a b : W,(model 17).Adj a b→
    pairs 17 (findPair 17 a b)=(a,b)∨pairs 17 (findPair 17 a b)=(b,a) := by decide
theorem pathCheck17 : ∀ i : Fin 28,
    ¬namedBridge 17 (pairs 17 i).1 (pairs 17 i).2 →
      (paths 17 i).head?=some (pairs 17 i).1 ∧
      (paths 17 i).getLast?=some (pairs 17 i).2 ∧
      (paths 17 i).IsChain (deleted 17 i).Adj := by decide
theorem finds18 : ∀ a b : W,(model 18).Adj a b→
    pairs 18 (findPair 18 a b)=(a,b)∨pairs 18 (findPair 18 a b)=(b,a) := by decide
theorem pathCheck18 : ∀ i : Fin 28,
    ¬namedBridge 18 (pairs 18 i).1 (pairs 18 i).2 →
      (paths 18 i).head?=some (pairs 18 i).1 ∧
      (paths 18 i).getLast?=some (pairs 18 i).2 ∧
      (paths 18 i).IsChain (deleted 18 i).Adj := by decide
theorem finds19 : ∀ a b : W,(model 19).Adj a b→
    pairs 19 (findPair 19 a b)=(a,b)∨pairs 19 (findPair 19 a b)=(b,a) := by decide
theorem pathCheck19 : ∀ i : Fin 28,
    ¬namedBridge 19 (pairs 19 i).1 (pairs 19 i).2 →
      (paths 19 i).head?=some (pairs 19 i).1 ∧
      (paths 19 i).getLast?=some (pairs 19 i).2 ∧
      (paths 19 i).IsChain (deleted 19 i).Adj := by decide

end CubicAttachment.NineteenBridge
