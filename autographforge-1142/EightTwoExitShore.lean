import DistinctShorePorts
import EightTwoExitComplete

/-! The two possible rooted eight-vertex shores at the seventeen-vertex cut. -/
namespace CubicAttachment.BridgeShore
open Finset SimpleGraph CubicLocalCut

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option maxHeartbeats 6000000

theorem eight_distinct_shore_types {A : Finset V} (S : Split G A)
    (cub : ∀ x,G.degree x=3) (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G) (size : (A\S.B).card=8)
    (diff : S.b≠S.outer) :
    (∃ E : G.induce ((A\S.B : Finset V) : Set V) ≃g EightTwoExit.model (EightTwoExit.rep 1),
      E ⟨S.b,S.bRest⟩=5 ∧ E ⟨S.outer,S.portRest⟩=6) ∨
    (∃ E : G.induce ((A\S.B : Finset V) : Set V) ≃g EightTwoExit.model (EightTwoExit.rep 4),
      E ⟨S.b,S.bRest⟩=4 ∧ E ⟨S.outer,S.portRest⟩=7) := by
  let C := A\S.B
  let I := G.induce (C : Set V)
  have size' : Fintype.card (C : Set V)=8 := (Fintype.card_coe C).trans size
  have each (x : (C : Set V)) : (boundary G C x.val).card+I.degree x=3 :=
    (SixTwoExit.boundary_add_induced_degree G C x).trans (cub x.val)
  have sizeU : (univ : Finset (C : Set V)).card=8 := card_univ.trans size'
  have edge_sum : (∑ x : (C : Set V),I.degree x)=22 := by
    have B : (∑ x : (C : Set V),(boundary G C x.val).card)=2 := by
      calc
        _ = ∑ x ∈ C.attach,(boundary G C x.val).card := by rw [Finset.univ_eq_attach]; rfl
        _ = ∑ x ∈ C,(boundary G C x).card := Finset.sum_attach C (fun x : V => (boundary G C x).card)
        _ = 2 := S.twoExits
    have h : (∑ x : (C : Set V),((boundary G C x.val).card+I.degree x)) =
        ∑ _x : (C : Set V),(3:ℕ) := sum_congr rfl fun x _=>each x
    rw [sum_add_distrib,B] at h
    simp only [sum_const,smul_eq_mul,sizeU] at h
    omega
  have d (x : (C : Set V)) : I.degree x=2 ∨ I.degree x=3 := by
    change (G.induce ((A\S.B : Finset V) : Set V)).degree x=2 ∨
      (G.induce ((A\S.B : Finset V) : Set V)).degree x=3
    rw [distinct_ports_profile G S cub diff x]
    split <;> decide
  rcases EightTwoExit.classify I size' d edge_sum (fun a b c=>tri a.val b.val c.val)
      (NinePort.drawing_of_embedding plane (SimpleGraph.Embedding.induce (C : Set V))) with HL|HR
  · obtain ⟨F⟩ := HL
    exact Or.inl (rooted_distinct_ports G S cub diff _ 5 6
      EightTwoExit.ports1 EightTwoExit.swap1 EightTwoExit.swap1_a EightTwoExit.swap1_b F)
  · obtain ⟨F⟩ := HR
    exact Or.inr (rooted_distinct_ports G S cub diff _ 4 7
      EightTwoExit.ports4 EightTwoExit.swap4 EightTwoExit.swap4_a EightTwoExit.swap4_b F)

#print axioms eight_distinct_shore_types
end CubicAttachment.BridgeShore
