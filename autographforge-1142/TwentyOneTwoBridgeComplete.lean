import TwentyOneTwoBridgeGlue
import TwentyOneTwoBridgeDistinct
import TwentyOneTwoBridgeAmbient0
import TwentyOneTwoBridgeAmbient1
import TwentyOneTwoBridgeAmbient2
import TwentyOneTwoBridgeAmbient3

/-! Exact isomorphism census and realizability of all four types. -/
namespace CubicAttachment.TwentyOneTwoBridge
open Finset SimpleGraph CubicLocalCut BridgeWeight
open scoped Sym2
set_option maxHeartbeats 6000000

theorem exact_classification {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {A : Finset V} (one : crossing G A=1) (size : A.card=21) {E : Finset (Sym2 V)}
    (marks : ∀ e∈E,Marked G A e) (two : E.card=2) :
    ∃! m : Model,Nonempty (G.induce (A : Set V) ≃g model m) := by
  obtain ⟨m,⟨F⟩⟩ := belongs_to_catalog G cub tri plane one size marks two
  refine ⟨m,⟨F⟩,?_⟩
  rintro n ⟨J⟩
  by_contra ne
  exact (distinct_models ne).false (J.symm.trans F)

private theorem map_bridge {V U : Type*} {G : SimpleGraph V} {H : SimpleGraph U}
    (F : G ≃g H) (x y : V) (m : G.IsBridge s(x,y)) :
    H.IsBridge s(F x,F y) := by
  rw [isBridge_iff] at m ⊢
  let J : H.deleteEdges {s(F x,F y)} →g G.deleteEdges {s(x,y)} :=
    ⟨F.symm,by
      intro a b ab
      obtain ⟨adj,ne⟩ := deleteEdges_adj.mp ab
      refine deleteEdges_adj.mpr ⟨F.symm.map_rel_iff.mpr adj,?_⟩
      intro h
      apply ne
      have eq : s(F.symm a,F.symm b)=s(x,y) := Set.mem_singleton_iff.mp h
      have result := congrArg (Sym2.map F) eq
      simpa using result⟩
  intro reach
  apply m
  have z := reach.map J
  change (G.deleteEdges {s(x,y)}).Reachable (F.symm (F x)) (F.symm (F y)) at z
  simpa using z

theorem mark_two_bridges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V} {m : Model}
    (F : model m ≃g G.induce (A : Set V)) :
    ∃ E : Finset (Sym2 V),E.card=2 ∧ ∀ e∈E,Marked G A e := by
  let t (i : Fin 2) := s(F (connectors m i).1,F (connectors m i).2)
  let e (i : Fin 2) : Sym2 V := Sym2.map Subtype.val (t i)
  have dis : e 0≠e 1 := by
    intro h
    have eq : t 0=t 1 := (Sym2.map.injective Subtype.val_injective) h
    exact connectors_distinct m ((Sym2.map.injective F.injective) eq)
  have mark (i : Fin 2) : Marked G A (e i) :=
    ⟨F (connectors m i).1,F (connectors m i).2,F.map_rel_iff.mpr (connector_adj m i),
      map_bridge F _ _ (connector_bridge m i),rfl⟩
  refine ⟨{e 0,e 1},card_pair dis,?_⟩
  intro v h
  rcases mem_insert.mp h with rfl|h
  · exact mark 0
  · obtain rfl := mem_singleton.mp h
    exact mark 1

/-- The same finite ambient order suffices for all four examples. -/
def Realized (m : Model) : Prop :=
  ∃ (G : SimpleGraph (Fin 30)) (_ : DecidableRel G.Adj) (A : Finset (Fin 30))
    (E : Finset (Sym2 (Fin 30))),
    G.Connected ∧ (∀ x,G.degree x=3) ∧
    (∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c) ∧ PlanarTheorem.HasIndependentEdgeDrawing G ∧
    A.card=21 ∧ crossing G A=1 ∧ E.card=2 ∧ (∀ e∈E,Marked G A e) ∧
    Nonempty (G.induce (A : Set (Fin 30)) ≃g model m)

private theorem realize {m : Model} (G : SimpleGraph (Fin 30)) [DecidableRel G.Adj]
    (A : Finset (Fin 30)) (F : model m ≃g G.induce (A : Set (Fin 30)))
    (conn : G.Connected) (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G) (size : A.card=21) (one : crossing G A=1) :
    Realized m := by
  obtain ⟨E,two,h⟩ := mark_two_bridges G F
  exact ⟨G,inferInstance,A,E,conn,cub,tri,plane,size,one,two,h,⟨F.symm⟩⟩

theorem realized (m : Model) : Realized m := by
  fin_cases m
  · exact realize W0.ambient W0.piece W0.piece_iso W0.ambient_connected W0.ambient_cubic W0.ambient_tri
      W0.ambient_planar W0.piece_size W0.piece_single_exit
  · exact realize W1.ambient W1.piece W1.piece_iso W1.ambient_connected W1.ambient_cubic W1.ambient_tri
      W1.ambient_planar W1.piece_size W1.piece_single_exit
  · exact realize W2.ambient W2.piece W2.piece_iso W2.ambient_connected W2.ambient_cubic W2.ambient_tri
      W2.ambient_planar W2.piece_size W2.piece_single_exit
  · exact realize W3.ambient W3.piece W3.piece_iso W3.ambient_connected W3.ambient_cubic W3.ambient_tri
      W3.ambient_planar W3.piece_size W3.piece_single_exit

#print axioms exact_classification
#print axioms realized
end CubicAttachment.TwentyOneTwoBridge
