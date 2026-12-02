import ShortLeafBridges
import PlanarTheorem

/-! Linear lower weights for nonempty regions, indexed by their number of exits. -/
namespace CubicAttachment.BridgeWeight
open Finset SimpleGraph CubicLocalCut
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem one_exit_odd (cub : ∀ v,G.degree v=3)
    {A : Finset V} (one : crossing G A=1) : Odd A.card := by
  have P := crossing_parity G cub A
  rw [one] at P
  exact ⟨A.card/2,by omega⟩

theorem planar_port_weight (cub : ∀ v,G.degree v=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {A : Finset V} (has : A.Nonempty) (openEdges : 0<crossing G A) :
    13≤A.card+4*crossing G A := by
  have nontrivial : 0<A.card := card_pos.mpr has
  by_cases one : crossing G A=1
  · have s := seven_of_single_crossing G cub tri (one_exit_odd G cub one) one
    have no : A.card≠7 := by
      intro E
      obtain ⟨f⟩ := PlanarCutBound.seven_cut_subdivision G cub tri E one
      exact (PlanarTheorem.geometric_exclusion plane).false f
    obtain ⟨k,ek⟩ := one_exit_odd G cub one
    omega
  · by_cases two : crossing G A=2
    · have s := CubicExtremalCut.two_exits_needs_six G cub tri has two
      omega
    · omega

theorem unrestricted_port_weight (cub : ∀ v,G.degree v=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    {A : Finset V} (has : A.Nonempty) (openEdges : 0<crossing G A) :
    10+2*(1-crossing G A%2)≤A.card+3*crossing G A := by
  have nontrivial : 0<A.card := card_pos.mpr has
  by_cases one : crossing G A=1
  · have s := seven_of_single_crossing G cub tri (one_exit_odd G cub one) one
    omega
  · by_cases two : crossing G A=2
    · have s := CubicExtremalCut.two_exits_needs_six G cub tri has two
      omega
    · by_cases three : crossing G A=3 <;> omega

#print axioms planar_port_weight
#print axioms unrestricted_port_weight
end CubicAttachment.BridgeWeight
