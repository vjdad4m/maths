import CardinalityEightTwoSevenRanksCore
namespace UnionClosedBoundary.EightTwoSeven
open Finset EightOneSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem v1_5 : ∀ s ∈ sixMasks, 237 ≤ s → s < 246 →
    auditCliques (good {s}) (fun Q => decide (∀ a ∈ Q, a ||| s = s))
      256 14 (board {s} 4) ∅ = true := by decide +kernel
#print axioms v1_5
end UnionClosedBoundary.EightTwoSeven
