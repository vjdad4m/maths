import EightTwoExitShore
import SeventeenBridgeShoreSizes
import SeventeenBridgeGlue
import ElevenComplete
import SeventeenBridgeModels

/-! Exact classification of seventeen-vertex planar bridge-bearing one-exit pieces. -/
namespace CubicAttachment.SeventeenBridge
open Finset SimpleGraph CubicLocalCut BridgeShore
open scoped Sym2
set_option maxHeartbeats 0

theorem exact_classification {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {A : Finset V} (size : A.card=17) (one : crossing G A=1)
    {u v : (A : Set V)} (uv : (G.induce (A : Set V)).Adj u v)
    (br : (G.induce (A : Set V)).IsBridge s(u,v)) :
    ∃! m : Fin 5, Nonempty (G.induce (A : Set V) ≃g model m) := by
  obtain ⟨S⟩ := internal_bridge_splits_one_exit G one uv br
  have ex : ∃ m : Fin 5, Nonempty (G.induce (A : Set V) ≃g model m) := by
    rcases seventeen_planar_shore_sizes G cub tri plane size S with Left|Right
    · obtain ⟨nine,eight,diff⟩ := Left
      obtain ⟨F⟩ := NinePort.nine_planar_cube
        (G.induce (S.B : Set V)) ((Fintype.card_coe S.B).trans nine)
        (one_edge_degree_profile G cub S.oneExit) (fun a b c=>tri a.val b.val c.val)
        (NinePort.drawing_of_embedding plane (SimpleGraph.Embedding.induce (S.B : Set V)))
      have fa : F ⟨S.a,S.aB⟩=Prisms.p1.port := detached_cube_iso_port G S cub F
      rcases eight_distinct_shore_types G S cub tri plane eight diff with a|b
      · obtain ⟨E,eb,_⟩ := a
        exact ⟨0, Glue0.glue G S F E fa eb⟩
      · obtain ⟨E,eb,_⟩ := b
        exact ⟨1, Glue1.glue G S F E fa eb⟩
    · obtain ⟨eleven,six⟩ := Right
      obtain ⟨m,M,⟨F⟩⟩ := ElevenPort.eleven_piece_on_single_edge G cub tri plane eleven S.oneExit
      have Dm : ∀ a : ElevenPort.V,(ElevenPort.model m).degree a=if a=10 then 2 else 3 := by
        rcases M with e|e|e <;> subst m <;> decide
      have fa : F ⟨S.a,S.aB⟩=10 := by
        have D := F.degree_eq ⟨S.a,S.aB⟩
        rw [detached_port_degree_two G S cub,Dm] at D
        by_contra no
        simp [no] at D
      obtain ⟨F0⟩ := SixTwoExit.six_with_two_exits_is_k33_minus_edge G cub tri six S.twoExits
      obtain ⟨E,eb,_⟩ := rooted_k33minus_iso G S cub F0
      rcases M with e|e|e
      · subst m; exact ⟨2, Glue2.glue G S F E fa eb⟩
      · subst m; exact ⟨3, Glue3.glue G S F E fa eb⟩
      · subst m; exact ⟨4, Glue4.glue G S F E fa eb⟩
  obtain ⟨m,⟨F⟩⟩ := ex
  refine ⟨m,⟨F⟩,?_⟩
  rintro n ⟨J⟩
  by_contra ne
  exact (distinct_models ne).false (J.symm.trans F)

#print axioms exact_classification
end CubicAttachment.SeventeenBridge
