import CubicOddDeficiency

namespace CubicOddDeficiency
open Finset SimpleGraph CubicCutQuotient CubicLocalCut
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem deficiency_cubic (hG : ∀ x,G.degree x=3) (conn : G.Connected)
    (S : Set V) :
    9*(Deleted G S).coe.oddComponents.ncard ≤
      Fintype.card V+9*S.ncard+2 := by
  obtain ⟨light,heavy,eq,cross,bound,cc⟩ :=
    deficiency_counting G 5 hG conn
      (fun s _ _ odd single=>five_of_single_crossing G hG odd single) S
  omega

#print axioms deficiency_cubic
end CubicOddDeficiency
