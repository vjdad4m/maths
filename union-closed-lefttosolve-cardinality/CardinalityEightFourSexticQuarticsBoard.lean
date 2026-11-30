import CardinalityEightFourSexticNormalizeCore
import CardinalityEightThreeSexticCoreShapes

namespace UnionClosedBoundary.FourSexticNormalize
open Finset ThreeSexticNormalize TwoSexticQuartics

def quarticProfile4 (S : Finset ℕ) : Prop :=
  searchPairedClique (fun a b => allowed S (a ||| b)) 70 17 (covered S 4) = false

instance (S : Finset ℕ) : Decidable (quarticProfile4 S) := by unfold quarticProfile4; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem quarticProfile4_checked (S : Finset ℕ) (h : shape4 S) : quarticProfile4 S := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms quarticProfile4_checked
end UnionClosedBoundary.FourSexticNormalize
