import TwentyOneTwoBridgeModels
import GraphRefinedFingerprint

namespace CubicAttachment.TwentyOneTwoBridge
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def signature (m : Model) : ℕ×ℕ×ℕ×ℕ×ℕ×ℕ := CommonNeighbor.rootedSignature (model m) (root m)
private def signatures : Model→ℕ×ℕ×ℕ×ℕ×ℕ×ℕ := ![(418, 1, 12, 20, 0, 74058),(370, 0, 8, 40, 0, 58794),(362, 2, 8, 60, 0, 56470),(370, 0, 8, 40, 0, 58894)]
private theorem computed_signature (m : Model) : signature m=signatures m := by
  fin_cases m <;> decide

theorem distinct_models {m n : Model} (ne : m≠n) : IsEmpty (model m ≃g model n) := by
  constructor
  intro F
  have eq : signature m=signature n := by
    have h : F (root m)=root n := by
      have d := F.degree_eq (root m)
      rw [model_degree,model_degree,if_pos rfl] at d
      by_contra hn
      simp [hn] at d
    have e := CommonNeighbor.rootedSignature_iso F (root m)
    rw [h] at e
    exact e
  rw [computed_signature,computed_signature] at eq
  exact ne ((by decide : Function.Injective signatures) eq)

#print axioms distinct_models
end CubicAttachment.TwentyOneTwoBridge
