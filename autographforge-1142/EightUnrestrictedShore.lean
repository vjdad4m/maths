import DistinctShorePorts
import EightTwoExitUnrestricted
import EightAllPortSwaps

namespace CubicAttachment.BridgeShore
open Finset SimpleGraph CubicLocalCut

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option maxHeartbeats 6000000

theorem eight_distinct_unrestricted {A : Finset V} (S : Split G A)
    (cub : ∀ x,G.degree x=3) (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (size : (A\S.B).card=8) (diff : S.b≠S.outer) :
    ∃ m : Fin 5,∃ E : G.induce ((A\S.B : Finset V) : Set V) ≃g EightTwoExit.model (EightTwoExit.rep m),
      E ⟨S.b,S.bRest⟩=EightTwoExit.bridgePort m ∧ E ⟨S.outer,S.portRest⟩=EightTwoExit.exteriorPort m := by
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
  obtain ⟨m,⟨E⟩⟩ := EightTwoExit.classify_unrestricted I size' d edge_sum (fun a b c=>tri a.val b.val c.val)
  obtain ⟨F,fb,fp⟩ := rooted_distinct_ports G S cub diff _ _ _
    (EightTwoExit.exact_ports m) (EightTwoExit.swapPorts m)
    (EightTwoExit.swap_bridge m) (EightTwoExit.swap_exterior m) E
  exact ⟨m,F,fb,fp⟩

#print axioms eight_distinct_unrestricted
end CubicAttachment.BridgeShore
