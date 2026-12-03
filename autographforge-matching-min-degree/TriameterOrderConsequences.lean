import ParametricCubicMetric
import EulerianTriameterBounds

namespace MaximumMatchingAugment.TriameterOrderConsequences
open SimpleGraph Finset
open ParametricDiamond

theorem rows5315_5318_counterexamples (m : ℕ) (pos : 0<m) :
    (hub m).Connected ∧ (hub m).IsRegularOfDegree 3 ∧
      4*Fintype.card (Hub m)≤3*TriangleFreeTriameter.triameter (hub m) := by
  refine ⟨hub_connected m,hub_cubic m,?_⟩
  rw [hub_order,triameter_exact]
  omega

theorem row5317 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (co : G.Connected)
    (h : 4*Fintype.card V≤3*EulerianDiameter.triameter G) : ¬∀ a,Even (G.degree a) := by
  intro evenDeg
  have q := EulerianDiameter.row5254 G co evenDeg
  omega

#print axioms rows5315_5318_counterexamples
#print axioms row5317
end MaximumMatchingAugment.TriameterOrderConsequences
