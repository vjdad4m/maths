import GenericPerturbation
import PlanarCutBound
import PlanarWitness28
import RupAggregation

/-! No cited nonplanarity step remains: plane drawings rule out the seven-vertex
obstruction using an orientation certificate checked in the kernel. -/
namespace CubicAttachment
namespace PlanarTheorem
open Finset SimpleGraph MatchingTotal SharpCoverTranslation PlanarCertificates
open PlanarObstructionData

/-- Only the nonintersection of edges without a common endpoint is needed.
A conventional straight-line planar drawing satisfies this predicate. -/
def HasIndependentEdgeDrawing {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ p : V→Point, ∀ a b c d,G.Adj a b → G.Adj c d →
    a≠c → a≠d → b≠c → b≠d →
    ¬∃ x,Segment (p a) (p b) x ∧ Segment (p c) (p d) x

theorem edges_correct :
    ∀ a b : Fin 7,(a,b)∈edgeList → Prisms.p0.G.Adj a b := by
  intro a b
  change (a,b)∈edgeList → Prisms.p0.bit a b = true
  fin_cases a <;> fin_cases b <;> decide

theorem geometric_exclusion {V : Type*} {G : SimpleGraph V}
    (plane : HasIndependentEdgeDrawing G) : IsEmpty (Prisms.p0.G ↪g G) := by
  obtain ⟨p,hp⟩ := plane
  constructor
  intro φ
  let q : Fin 7→Point := fun a=>p (φ a)
  have no : NoCross q := by
    intro a b c d e f h
    simp [List.nodup_cons] at h
    obtain ⟨⟨ab,ac,ad⟩,⟨bc,bd⟩,cd⟩ := h
    exact hp (φ a) (φ b) (φ c) (φ d) (φ.map_rel_iff.mpr (edges_correct a b e))
      (φ.map_rel_iff.mpr (edges_correct c d f))
      (fun Z=>ac (φ.injective Z)) (fun Z=>ad (φ.injective Z))
      (fun Z=>bc (φ.injective Z)) (fun Z=>bd (φ.injective Z))
  obtain ⟨r,g,x⟩ := perturb_noCross q no
  exact no_generic_diagram r g x

theorem planar_edge_cover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (deg : ∀u,G.degree u=3) (conn : G.Connected)
    (tri : ∀ u v w,G.Adj u v → G.Adj u w → ¬G.Adj v w)
    (plane : HasIndependentEdgeDrawing G) :
    ∃ E : Family V,EdgeCover G E ∧
      E.card≤Fintype.card V/2+(Fintype.card V+2)/30 :=
  PlanarCutBound.sharp_no_k33_subdivision G deg conn tri (geometric_exclusion plane)

theorem example_drawn : HasIndependentEdgeDrawing PlanarWitness28.G := by
  obtain ⟨p,inj,vertex,edge⟩ := PlanarWitness28.actual_drawing
  refine ⟨p,?_⟩
  intro a b c d ab cd ac ad bc bd bad
  obtain ⟨x,hab,hcd⟩ := bad
  obtain ⟨i,ei⟩ := (PlanarWitness28.graph_edges a b).mp ab
  obtain ⟨j,ej⟩ := (PlanarWitness28.graph_edges c d).mp cd
  have E : ends PlanarWitness28.endpoint i={a,b} := by
    rcases ei with ei|ei <;> unfold ends <;> rw [ei]; all_goals simp [Finset.pair_comm]
  have F : ends PlanarWitness28.endpoint j={c,d} := by
    rcases ej with ej|ej <;> unfold ends <;> rw [ej]; all_goals simp [Finset.pair_comm]
  have r : Disjoint ({a,b}:Finset _) {c,d} := by
    rw [Finset.disjoint_left]
    intro x h g
    simp only [mem_insert,mem_singleton] at h g
    rcases h with rfl|rfl <;> rcases g with h|h
    · exact ac h
    · exact ad h
    · exact bc h
    · exact bd h
  have ne : i≠j := by
    intro h; subst j
    rw [←E,←F] at r
    have H := Finset.disjoint_left.mp r
    exact H (mem_insert_self _ _) (mem_insert_self _ _)
  have h1 : Segment (p (PlanarWitness28.endpoint i).1) (p (PlanarWitness28.endpoint i).2) x := by
    rcases ei with e|e
    · simpa only [e] using hab
    · rw [e]
      exact (segment_swap _ _ _).mp hab
  have h2 : Segment (p (PlanarWitness28.endpoint j).1) (p (PlanarWitness28.endpoint j).2) x := by
    rcases ej with e|e
    · simpa only [e] using hcd
    · rw [e]
      exact (segment_swap _ _ _).mp hcd
  obtain ⟨w,hi,hj,_⟩ := edge i j x ne h1 h2
  exact Finset.disjoint_left.mp r (E ▸ hi) (F ▸ hj)

#print axioms geometric_exclusion
#print axioms planar_edge_cover
#print axioms example_drawn
end PlanarTheorem
end CubicAttachment
