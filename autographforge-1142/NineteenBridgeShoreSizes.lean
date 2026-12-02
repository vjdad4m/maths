import EightPlanarTwoExitPorts
import ShortLeafBridges

/-! The three possible shore sizes at order nineteen. -/
namespace CubicAttachment.BridgeShore
open Finset SimpleGraph CubicLocalCut

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem nineteen_planar_shore_sizes (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {A : Finset V} (size : A.card=19) (S : Split G A) :
    (S.B.card=9 ∧ (A\S.B).card=10) ∨
    (S.B.card=11 ∧ (A\S.B).card=8 ∧ S.b≠S.outer) ∨
    (S.B.card=13 ∧ (A\S.B).card=6) := by
  have P := crossing_parity G cub S.B
  rw [S.oneExit] at P
  have odd : Odd S.B.card := ⟨S.B.card/2, by omega⟩
  have atLeastSeven := seven_of_single_crossing G cub tri odd S.oneExit
  have notSeven : S.B.card≠7 := by
    intro h
    obtain ⟨f⟩ := PlanarCutBound.seven_cut_subdivision G cub tri h S.oneExit
    exact (PlanarTheorem.geometric_exclusion plane).false f
  have atLeastSix := CubicExtremalCut.two_exits_needs_six G cub tri
    (show (A\S.B).Nonempty from ⟨S.b,S.bRest⟩) S.twoExits
  have total := card_sdiff_add_card_eq_card S.subset
  rw [size] at total
  have fork : (S.B.card=9 ∧ (A\S.B).card=10) ∨
      (S.B.card=11 ∧ (A\S.B).card=8) ∨ (S.B.card=13 ∧ (A\S.B).card=6) := by
    rcases odd with ⟨k,hk⟩
    omega
  rcases fork with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h.1,h.2,eight_planar_shore_has_distinct_ports G cub tri plane S h.2⟩)
  · exact Or.inr (Or.inr h)

#print axioms nineteen_planar_shore_sizes
end CubicAttachment.BridgeShore
