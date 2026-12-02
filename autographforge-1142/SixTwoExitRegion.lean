import SixTwoExitComplete
import CubicLocalCut

/-! The minimum two-exit six-vertex piece is determined up to isomorphism. -/
namespace CubicAttachment.SixTwoExit
open Finset SimpleGraph CubicLocalCut

variable {X : Type*} [Fintype X] [DecidableEq X]
variable (H : SimpleGraph X) [DecidableRel H.Adj]

private theorem boundary_add_induced_degree (s : Finset X) (x : s) :
    (boundary H s x.val).card + (H.induce (s : Set X)).degree x = H.degree x.val := by
  let I := H.induce (s : Set X)
  have E : ((I.neighborFinset x).image Subtype.val) = (H.neighborFinset x.val)∩s := by
    ext y
    rw [mem_image,mem_inter,mem_neighborFinset]
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨(I.mem_neighborFinset x u).mp hu,u.prop⟩
    · rintro ⟨a,m⟩
      exact ⟨⟨y,m⟩,(I.mem_neighborFinset x ⟨y,m⟩).mpr a,rfl⟩
  have C := congrArg Finset.card E
  rw [card_image_of_injective _ Subtype.val_injective,card_neighborFinset_eq_degree] at C
  have D := card_sdiff_add_card_inter (H.neighborFinset x.val) s
  rw [←C,card_neighborFinset_eq_degree] at D
  exact D

theorem six_with_two_exits_is_k33_minus_edge
    (cub : ∀ x,H.degree x=3)
    (tri : ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c)
    {s : Finset X} (size : s.card=6) (exits : crossing H s=2) :
    Nonempty (H.induce (s : Set X) ≃g model 62) := by
  let I := H.induce (s : Set X)
  have size' : Fintype.card (s : Set X)=6 := (Fintype.card_coe s).trans size
  have each (x : (s : Set X)) : (boundary H s x.val).card+I.degree x=3 :=
    (boundary_add_induced_degree H s x).trans (cub x.val)
  have sizeU : (univ : Finset (s : Set X)).card=6 := card_univ.trans size'
  have edge_sum : (∑ x : (s : Set X),I.degree x)=16 := by
    have B : (∑ x : (s : Set X),(boundary H s x.val).card)=2 := by
      calc
        _ = ∑ x ∈ s.attach,(boundary H s x.val).card := by rw [Finset.univ_eq_attach]; rfl
        _ = ∑ x ∈ s,(boundary H s x).card := Finset.sum_attach s (fun x : X => (boundary H s x).card)
        _ = 2 := exits
    have h : (∑ x : (s : Set X),((boundary H s x.val).card+I.degree x)) =
        ∑ _x : (s : Set X),(3:ℕ) := sum_congr rfl fun x _=>each x
    rw [sum_add_distrib,B] at h
    simp only [sum_const,smul_eq_mul,sizeU] at h
    omega
  have edgeN : I.edgeFinset.card=8 := by
    have hs := I.sum_degrees_eq_twice_card_edges
    rw [edge_sum] at hs
    omega
  exact triangle_free_eight_edges_six I size' (fun x=>by have h:=each x; omega) edgeN
    (fun a b c=>tri a.val b.val c.val)

#print axioms six_with_two_exits_is_k33_minus_edge
end CubicAttachment.SixTwoExit
