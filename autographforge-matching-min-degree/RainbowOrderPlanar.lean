import RainbowOrderExact
import LapThresholdPlanarity

namespace MaximumMatchingAugment.RainbowOrderExact
open SimpleGraph LapComplement

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem rows5304_5305_5306_5307
    (eq : RainbowExtension.rainbowNumber G 3=Fintype.card V) :
    Planar G ∧ G.CliqueFree 4 ∧ RainbowExtension.ClawFree G ∧ (∀ a,G.degree a≤3) := by
  have c := degree_two_of_order G eq
  exact ⟨LapComplement.planar_of_degree_at_most_two G c, k4free G c,
    clawfree G c,fun a=>(c a).trans (by decide)⟩

#print axioms rows5304_5305_5306_5307
end MaximumMatchingAugment.RainbowOrderExact
