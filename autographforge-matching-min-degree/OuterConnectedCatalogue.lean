import OuterConnectedIndependence
import OuterConnectedClaw
import OuterConnectedBasis

namespace MaximumMatchingAugment.OuterConnectedIndependence
open SimpleGraph MatchingTotal Finset
open NonplanarOrderRowsFurther (OuterConnected outerNumber)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
private theorem optimal {G : SimpleGraph V} (valid : ∃ D,OuterConnected G D) :
    ∃ D : Finset V,D.card=outerNumber G ∧ OuterConnected G D := by
  obtain ⟨D,h⟩ := valid
  apply Nat.sInf_mem (s:={n | ∃ D : Finset V,D.card=n ∧ OuterConnected G D})
  exact ⟨D.card,D,rfl,h⟩

theorem row5339 (valid : ∃ D,OuterConnected G D) (bad : 2*outerNumber G<G.indepNum) :
    ¬RainbowExtension.ClawFree G := by
  intro c
  obtain ⟨D,eq,h⟩ := optimal valid
  have b := claw_bound G c h.1
  omega

theorem row5341 (valid : ∃ D,OuterConnected G D) (bad : 2*outerNumber G<G.indepNum) :
    ¬∀ a,G.degree a≤3 := by
  intro cap
  obtain ⟨D,eq,h⟩ := optimal valid
  have e : (↑(Dᶜ : Finset V) : Set V)={v | v∉D} := by ext v; simp
  have b := subcubic_bound G cap h.1 (by rw [e]; exact h.2)
  omega

theorem row5340 (valid : ∃ D,OuterConnected G D) (bad : 2*outerNumber G<G.indepNum) :
    ¬G.IsRegularOfDegree 3 :=
  fun cubic=>row5341 G valid bad (fun a=>(cubic a).le)

#print axioms row5339
#print axioms row5340
#print axioms row5341
end MaximumMatchingAugment.OuterConnectedIndependence
