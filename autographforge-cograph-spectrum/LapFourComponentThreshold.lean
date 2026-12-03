import LapFourWeakPlanarity
import LapOrderBound

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every component is either small, or every degree in it is at most two. -/
def LapFourComponents : Prop :=
  ∀ C : G.ConnectedComponent,
    let _ : Fintype C.supp := Fintype.ofFinite _
    let _ : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
    Fintype.card C.supp≤4 ∨ ∀ i : C.supp,C.toSimpleGraph.degree i≤2

/-- The non-strict threshold 4 has an exact component characterization. -/
theorem lap_le_four_iff_components :
    (∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤4) ↔ LapFourComponents G := by
  classical
  constructor
  · intro ub C
    let : Fintype C.supp := Fintype.ofFinite _
    let : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
    let H := C.toSimpleGraph
    by_cases small : Fintype.card C.supp≤4
    · exact Or.inl small
    · right
      intro c
      change H.degree c≤2
      have up (a : ℝ) (ra : (H.lapMatrix ℝ).charpoly.IsRoot a) : a≤4 :=
        ub a (component_root_is_host_root G C a ra)
      have deg := (H.degree_le_maxDegree c).trans (lap_le_four_max_degree_three H up)
      by_contra! h
      have d : H.degree c=3 := by omega
      have g := connected_degree_three_lap_gap H C.connected_toSimpleGraph
        (show 5≤Fintype.card C.supp by omega) c d 4 up
      norm_num at g
  · intro caps a ar
    obtain ⟨C,cr⟩ := host_root_is_component_root G ar
    let : Fintype C.supp := Fintype.ofFinite _
    let : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
    let : DecidableRel C.toSimpleGraphᶜ.Adj := Classical.decRel _
    change (C.toSimpleGraph.lapMatrix ℝ).charpoly.IsRoot a at cr
    rcases caps C with n|degree
    · exact (root_le_order C.toSimpleGraph cr).trans (by exact_mod_cast n)
    · exact lapRoot_le_four C.toSimpleGraph degree a cr

#print axioms lap_le_four_iff_components
end LapComplement
