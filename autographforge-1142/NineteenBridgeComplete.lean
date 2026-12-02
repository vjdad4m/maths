import NineteenBridgeShoreSizes
import NineteenBridgeGlue
import NineteenBridgeDistinct
import TenPortShore
import ElevenComplete
import EightTwoExitShore
import ThirteenComplete

/-! All nineteen-vertex planar bridge-bearing induced one-exit pieces. -/
namespace CubicAttachment.NineteenBridge
open Finset SimpleGraph CubicLocalCut BridgeShore
open scoped Sym2
set_option maxHeartbeats 0

theorem exact_classification {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {A : Finset V} (size : A.card=19) (one : crossing G A=1)
    {u v : (A : Set V)} (uv : (G.induce (A : Set V)).Adj u v)
    (br : (G.induce (A : Set V)).IsBridge s(u,v)) :
    ∃! m : Model, Nonempty (G.induce (A : Set V) ≃g model m) := by
  obtain ⟨S⟩ := internal_bridge_splits_one_exit G one uv br
  have ex : ∃ m : Model, Nonempty (G.induce (A : Set V) ≃g model m) := by
    rcases nineteen_planar_shore_sizes G cub tri plane size S with C|C|C
    · obtain ⟨nine,ten⟩ := C
      obtain ⟨F⟩ := NinePort.nine_planar_cube
        (G.induce (S.B : Set V)) ((Fintype.card_coe S.B).trans nine)
        (one_edge_degree_profile G cub S.oneExit) (fun a b c=>tri a.val b.val c.val)
        (NinePort.drawing_of_embedding plane (SimpleGraph.Embedding.induce (S.B : Set V)))
      have fa := detached_cube_iso_port G S cub F
      by_cases same : S.b=S.outer
      · obtain ⟨E,eb,_⟩ := TenCommonPort.common_rooted_iso G S cub tri plane ten same
        exact ⟨fromCommon,glueShared G S F E fa eb⟩
      · obtain ⟨i,E,eb,_⟩ := ten_distinct_planar_shore G S cub tri plane ten same
        exact ⟨fromTen i,glue910 G S i F E fa eb⟩
    · obtain ⟨eleven,eight,diff⟩ := C
      obtain ⟨m,M,⟨F⟩⟩ := ElevenPort.eleven_piece_on_single_edge G cub tri plane eleven S.oneExit
      have K : ∃ k : Fin 3, m=elevenIndex k := by
        rcases M with e|e|e
        · exact ⟨0,e⟩
        · exact ⟨1,e⟩
        · exact ⟨2,e⟩
      obtain ⟨k,rfl⟩ := K
      have Dm : ∀ a : ElevenPort.V,(ElevenPort.model (elevenIndex k)).degree a=if a=10 then 2 else 3 := by
        fin_cases k <;> decide
      have fa : F ⟨S.a,S.aB⟩=10 := by
        have D := F.degree_eq ⟨S.a,S.aB⟩
        rw [detached_port_degree_two G S cub,Dm] at D
        by_contra no
        simp [no] at D
      rcases eight_distinct_shore_types G S cub tri plane eight diff with a|b
      · obtain ⟨E,eb,_⟩ := a
        exact ⟨fromEleven k 0,glue118 G S k 0 F E fa eb⟩
      · obtain ⟨E,eb,_⟩ := b
        exact ⟨fromEleven k 1,glue118 G S k 1 F E fa eb⟩
    · obtain ⟨thirteen,six⟩ := C
      obtain ⟨m,⟨F⟩⟩ := ThirteenPort.thirteen_planar_classification
        (G.induce (S.B : Set V)) ((Fintype.card_coe S.B).trans thirteen)
        (one_edge_degree_profile G cub S.oneExit) (fun a b c=>tri a.val b.val c.val)
        (NinePort.drawing_of_embedding plane (SimpleGraph.Embedding.induce (S.B : Set V)))
      have fa : F ⟨S.a,S.aB⟩=12 := by
        have D := F.degree_eq ⟨S.a,S.aB⟩
        rw [detached_port_degree_two G S cub,ThirteenPort.model_degree] at D
        by_contra no
        simp [no] at D
      obtain ⟨E₀⟩ := SixTwoExit.six_with_two_exits_is_k33_minus_edge G cub tri six S.twoExits
      obtain ⟨E,eb,_⟩ := rooted_k33minus_iso G S cub E₀
      exact ⟨fromThirteen m,glue136 G S m F E fa eb⟩
  obtain ⟨m,⟨F⟩⟩ := ex
  refine ⟨m,⟨F⟩,?_⟩
  rintro n ⟨J⟩
  by_contra ne
  exact (distinct_models ne).false (J.symm.trans F)

#print axioms exact_classification
end CubicAttachment.NineteenBridge
