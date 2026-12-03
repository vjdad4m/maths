import NineteenBridgeCountsData

namespace CubicAttachment.NineteenBridge
open Finset SimpleGraph
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem finds28 : ∀ a b : W,(model 28).Adj a b→
    pairs 28 (findPair 28 a b)=(a,b)∨pairs 28 (findPair 28 a b)=(b,a) := by decide
theorem pathCheck28 : ∀ i : Fin 28,
    ¬namedBridge 28 (pairs 28 i).1 (pairs 28 i).2 →
      (paths 28 i).head?=some (pairs 28 i).1 ∧
      (paths 28 i).getLast?=some (pairs 28 i).2 ∧
      (paths 28 i).IsChain (deleted 28 i).Adj := by decide

end CubicAttachment.NineteenBridge
