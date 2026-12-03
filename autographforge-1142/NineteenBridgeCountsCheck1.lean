import NineteenBridgeCountsData

namespace CubicAttachment.NineteenBridge
open Finset SimpleGraph
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem finds4 : ∀ a b : W,(model 4).Adj a b→
    pairs 4 (findPair 4 a b)=(a,b)∨pairs 4 (findPair 4 a b)=(b,a) := by decide
theorem pathCheck4 : ∀ i : Fin 28,
    ¬namedBridge 4 (pairs 4 i).1 (pairs 4 i).2 →
      (paths 4 i).head?=some (pairs 4 i).1 ∧
      (paths 4 i).getLast?=some (pairs 4 i).2 ∧
      (paths 4 i).IsChain (deleted 4 i).Adj := by decide
theorem finds5 : ∀ a b : W,(model 5).Adj a b→
    pairs 5 (findPair 5 a b)=(a,b)∨pairs 5 (findPair 5 a b)=(b,a) := by decide
theorem pathCheck5 : ∀ i : Fin 28,
    ¬namedBridge 5 (pairs 5 i).1 (pairs 5 i).2 →
      (paths 5 i).head?=some (pairs 5 i).1 ∧
      (paths 5 i).getLast?=some (pairs 5 i).2 ∧
      (paths 5 i).IsChain (deleted 5 i).Adj := by decide
theorem finds6 : ∀ a b : W,(model 6).Adj a b→
    pairs 6 (findPair 6 a b)=(a,b)∨pairs 6 (findPair 6 a b)=(b,a) := by decide
theorem pathCheck6 : ∀ i : Fin 28,
    ¬namedBridge 6 (pairs 6 i).1 (pairs 6 i).2 →
      (paths 6 i).head?=some (pairs 6 i).1 ∧
      (paths 6 i).getLast?=some (pairs 6 i).2 ∧
      (paths 6 i).IsChain (deleted 6 i).Adj := by decide
theorem finds7 : ∀ a b : W,(model 7).Adj a b→
    pairs 7 (findPair 7 a b)=(a,b)∨pairs 7 (findPair 7 a b)=(b,a) := by decide
theorem pathCheck7 : ∀ i : Fin 28,
    ¬namedBridge 7 (pairs 7 i).1 (pairs 7 i).2 →
      (paths 7 i).head?=some (pairs 7 i).1 ∧
      (paths 7 i).getLast?=some (pairs 7 i).2 ∧
      (paths 7 i).IsChain (deleted 7 i).Adj := by decide

end CubicAttachment.NineteenBridge
