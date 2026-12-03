import LapThreePathObstruction
import LapComponentRoots

open Finset Matrix Polynomial SimpleGraph
namespace CographSpectrum
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def componentOrder (C : G.ConnectedComponent) : ℕ :=
  @Fintype.card C.supp (Fintype.ofFinite _)

/-- The Laplacian threshold 3 is equivalent to having at most three
vertices in each connected component. -/
theorem lap_le_three_iff_small_components :
    (∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤3) ↔
      (∀ C : G.ConnectedComponent,componentOrder G C≤3) := by
  classical
  constructor
  · intro ub C
    let : Fintype C.supp := Fintype.ofFinite _
    let : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
    have component_ub (a : ℝ) (ra : (C.toSimpleGraph.lapMatrix ℝ).charpoly.IsRoot a) : a≤3 :=
      ub a (LapComplement.component_root_is_host_root G C a ra)
    by_contra! order
    change 3<Fintype.card C.supp at order
    have cog := lap_le_three_is_cograph C.toSimpleGraph component_ub
    have mx := connected_cograph_top C.toSimpleGraph (show 2≤Fintype.card C.supp by omega)
      C.connected_toSimpleGraph cog
    have c := component_ub _ mx.1
    exact (not_le_of_gt order) (by exact_mod_cast c)
  · intro sizes a ra
    obtain ⟨C,c⟩ := LapComplement.host_root_is_component_root G ra
    let : Fintype C.supp := Fintype.ofFinite _
    let : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
    let : DecidableRel C.toSimpleGraphᶜ.Adj := Classical.decRel _
    change (C.toSimpleGraph.lapMatrix ℝ).charpoly.IsRoot a at c
    have p := LapComplement.root_le_order C.toSimpleGraph c
    exact p.trans (by exact_mod_cast sizes C)

#print axioms lap_le_three_iff_small_components
end CographSpectrum
