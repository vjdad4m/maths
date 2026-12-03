import SegmentComponentGlue
import K4SegmentCertificate
import LapForkFromDegreeThree
import LapComponentRoots
import LapThresholdPlanarity

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def segmentLayoutOfEmbedding {U W : Type*} {H : SimpleGraph U} {J : SimpleGraph W}
    (L : SegmentLayout J) (e : U ↪ W) (edges : ∀ a b,H.Adj a b → J.Adj (e a) (e b)) :
    SegmentLayout H where
  point := fun a=>L.point (e a)
  inj := L.inj.comp e.injective
  avoids := fun adj v s hs ht=>L.avoids (edges _ _ adj) (e v) s hs ht
  apart := fun adj ed s t hs ht hs' ht' eq=>
    (L.apart (edges _ _ adj) (edges _ _ ed) s t hs ht hs' ht' eq).imp
      (fun h=>⟨e.injective h.1,e.injective h.2⟩)
      (fun h=>⟨e.injective h.1,e.injective h.2⟩)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def segmentLayoutOfOrderLE4 (size : Fintype.card V≤4) : SegmentLayout G := by
  let f := Fintype.equivFin V
  let g (a : V) : Fin 4 := ⟨(f a).val,(f a).isLt.trans_le size⟩
  have inj : Function.Injective g := fun a b eq=>
    f.injective (Fin.ext (congrArg (fun v : Fin 4=>v.val) eq))
  exact segmentLayoutOfEmbedding completeFourLayout ⟨g,inj⟩
    (fun a b e=>fun h=>e.ne (inj h))

theorem lap_le_four_max_degree_three
    (upper : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤4) :
    G.maxDegree≤3 := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro i
  by_contra! p
  have d : 0<G.degree i := by omega
  have b := degree_succ_le_lap_bound G i d 4 upper
  have l : (4:ℝ)≤G.degree i := by exact_mod_cast (show 4≤G.degree i by omega)
  linarith

noncomputable def lapFourComponentLayout
    (upper : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤4) (C : G.ConnectedComponent) :
    SegmentLayout C.toSimpleGraph := by
  classical
  let : Fintype C.supp := Fintype.ofFinite _
  let : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
  let H := C.toSimpleGraph
  by_cases small : Fintype.card C.supp≤4
  · exact segmentLayoutOfOrderLE4 H small
  have ub (a : ℝ) (ra : (H.lapMatrix ℝ).charpoly.IsRoot a) : a≤4 :=
    upper a (component_root_is_host_root G C a ra)
  have size : 5≤Fintype.card C.supp := by omega
  have cap (c : C.supp) : H.degree c≤2 := by
    have d := (H.degree_le_maxDegree c).trans (lap_le_four_max_degree_three H ub)
    by_contra! e
    have dc : H.degree c=3 := by omega
    have gap := connected_degree_three_lap_gap H C.connected_toSimpleGraph size c dc 4 ub
    norm_num at gap
  exact (lowDegreeCyclicLayout H cap).toSegmentLayout

/-- Physical catalogue row 5047, at the non-strict spectral threshold. -/
theorem row5047 (upper : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤4) : Planar G :=
  (gluedSegmentLayout G (lapFourComponentLayout G upper)).planar

/-- Physical catalogue row 5048. -/
theorem row5048 (upper : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤4) :
    Planar G ∧ G.maxDegree≤3 := ⟨row5047 G upper,lap_le_four_max_degree_three G upper⟩

#print axioms row5047
#print axioms row5048
end LapComplement
