import ParityOrder
import NinePortGraphs
import Mathlib.Tactic.FinCases

/-! Explicit topological K₃,₃ obstructions. Each equation comes from a pair
of disjoint edges. In the sum every height term cancels, leaving the three
order comparisons for the right side, which sum to one. -/
namespace CubicAttachment.NinePort
open Finset SimpleGraph PlanarTheorem ParitySegments
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option linter.unusedSimpArgs false

theorem no_model_0 (plane : HasIndependentEdgeDrawing (model 0)) : False := by
  obtain ⟨p,inj,disjoint⟩ := drawing_distinct_x (model 0) (by decide) plane
  have neq (a b : V) (h : a≠b) : (p a).1≠(p b).1 := fun r=>h (inj r)
  have no (a b c d : V) (A : a≠b) (B : c≠d)
      (AC : a≠c) (AD : a≠d) (BC : b≠c) (BD : b≠d)
      (AB : (model 0).Adj a b) (CD : (model 0).Adj c d) :
      term (p a) (p b) (p c)+term (p a) (p b) (p d)+term (p c) (p d) (p a)+term (p c) (p d) (p b)+
      orderTerm (p c) (p a)+orderTerm (p d) (p a)+orderTerm (p c) (p b)+orderTerm (p d) (p b)=0 := by
    have H := independent_pair (p a) (p b) (p c) (p d) (neq _ _ A) (neq _ _ B)
      (neq _ _ AC) (neq _ _ AD) (neq _ _ BC) (neq _ _ BD) (disjoint _ _ _ _ AB CD AC AD BC BD)
    rw [inter_order _ _ _ (neq _ _ AC.symm) (neq _ _ AD.symm),
      inter_order _ _ _ (neq _ _ BC.symm) (neq _ _ BD.symm)] at H
    simpa only [add_assoc] using H
  have h0 := no 1 8 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 := no 8 0 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := no 0 3 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 := no 1 8 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 := no 8 0 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 := no 0 3 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6 := no 1 8 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7 := no 8 0 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8 := no 0 3 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h9 := no 1 8 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10 := no 8 0 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11 := no 0 3 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12 := no 1 4 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13 := no 1 4 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h14 := no 1 4 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h15 := no 1 4 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h16 := no 1 2 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h17 := no 2 5 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h18 := no 1 2 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h19 := no 2 5 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h20 := no 1 2 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h21 := no 2 5 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h22 := no 1 2 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h23 := no 2 5 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h24 := no 6 3 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h25 := no 6 3 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h26 := no 6 4 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h27 := no 6 4 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h28 := no 6 5 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h29 := no 6 5 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r0 := order_swap (p 3) (p 4) (neq 3 4 (by decide))
  have r1 := order_swap (p 3) (p 5) (neq 3 5 (by decide))
  have r2 := order_swap (p 4) (p 5) (neq 4 5 (by decide))
  have allPairs :
      (term (p 1) (p 8) (p 6) + term (p 1) (p 8) (p 4) + term (p 6) (p 4) (p 1) + term (p 6) (p 4) (p 8) + orderTerm (p 6) (p 1) + orderTerm (p 4) (p 1) + orderTerm (p 6) (p 8) + orderTerm (p 4) (p 8)) +
      (term (p 8) (p 0) (p 6) + term (p 8) (p 0) (p 4) + term (p 6) (p 4) (p 8) + term (p 6) (p 4) (p 0) + orderTerm (p 6) (p 8) + orderTerm (p 4) (p 8) + orderTerm (p 6) (p 0) + orderTerm (p 4) (p 0)) +
      (term (p 0) (p 3) (p 6) + term (p 0) (p 3) (p 4) + term (p 6) (p 4) (p 0) + term (p 6) (p 4) (p 3) + orderTerm (p 6) (p 0) + orderTerm (p 4) (p 0) + orderTerm (p 6) (p 3) + orderTerm (p 4) (p 3)) +
      (term (p 1) (p 8) (p 6) + term (p 1) (p 8) (p 5) + term (p 6) (p 5) (p 1) + term (p 6) (p 5) (p 8) + orderTerm (p 6) (p 1) + orderTerm (p 5) (p 1) + orderTerm (p 6) (p 8) + orderTerm (p 5) (p 8)) +
      (term (p 8) (p 0) (p 6) + term (p 8) (p 0) (p 5) + term (p 6) (p 5) (p 8) + term (p 6) (p 5) (p 0) + orderTerm (p 6) (p 8) + orderTerm (p 5) (p 8) + orderTerm (p 6) (p 0) + orderTerm (p 5) (p 0)) +
      (term (p 0) (p 3) (p 6) + term (p 0) (p 3) (p 5) + term (p 6) (p 5) (p 0) + term (p 6) (p 5) (p 3) + orderTerm (p 6) (p 0) + orderTerm (p 5) (p 0) + orderTerm (p 6) (p 3) + orderTerm (p 5) (p 3)) +
      (term (p 1) (p 8) (p 7) + term (p 1) (p 8) (p 4) + term (p 7) (p 4) (p 1) + term (p 7) (p 4) (p 8) + orderTerm (p 7) (p 1) + orderTerm (p 4) (p 1) + orderTerm (p 7) (p 8) + orderTerm (p 4) (p 8)) +
      (term (p 8) (p 0) (p 7) + term (p 8) (p 0) (p 4) + term (p 7) (p 4) (p 8) + term (p 7) (p 4) (p 0) + orderTerm (p 7) (p 8) + orderTerm (p 4) (p 8) + orderTerm (p 7) (p 0) + orderTerm (p 4) (p 0)) +
      (term (p 0) (p 3) (p 7) + term (p 0) (p 3) (p 4) + term (p 7) (p 4) (p 0) + term (p 7) (p 4) (p 3) + orderTerm (p 7) (p 0) + orderTerm (p 4) (p 0) + orderTerm (p 7) (p 3) + orderTerm (p 4) (p 3)) +
      (term (p 1) (p 8) (p 7) + term (p 1) (p 8) (p 5) + term (p 7) (p 5) (p 1) + term (p 7) (p 5) (p 8) + orderTerm (p 7) (p 1) + orderTerm (p 5) (p 1) + orderTerm (p 7) (p 8) + orderTerm (p 5) (p 8)) +
      (term (p 8) (p 0) (p 7) + term (p 8) (p 0) (p 5) + term (p 7) (p 5) (p 8) + term (p 7) (p 5) (p 0) + orderTerm (p 7) (p 8) + orderTerm (p 5) (p 8) + orderTerm (p 7) (p 0) + orderTerm (p 5) (p 0)) +
      (term (p 0) (p 3) (p 7) + term (p 0) (p 3) (p 5) + term (p 7) (p 5) (p 0) + term (p 7) (p 5) (p 3) + orderTerm (p 7) (p 0) + orderTerm (p 5) (p 0) + orderTerm (p 7) (p 3) + orderTerm (p 5) (p 3)) +
      (term (p 1) (p 4) (p 6) + term (p 1) (p 4) (p 3) + term (p 6) (p 3) (p 1) + term (p 6) (p 3) (p 4) + orderTerm (p 6) (p 1) + orderTerm (p 3) (p 1) + orderTerm (p 6) (p 4) + orderTerm (p 3) (p 4)) +
      (term (p 1) (p 4) (p 6) + term (p 1) (p 4) (p 5) + term (p 6) (p 5) (p 1) + term (p 6) (p 5) (p 4) + orderTerm (p 6) (p 1) + orderTerm (p 5) (p 1) + orderTerm (p 6) (p 4) + orderTerm (p 5) (p 4)) +
      (term (p 1) (p 4) (p 7) + term (p 1) (p 4) (p 3) + term (p 7) (p 3) (p 1) + term (p 7) (p 3) (p 4) + orderTerm (p 7) (p 1) + orderTerm (p 3) (p 1) + orderTerm (p 7) (p 4) + orderTerm (p 3) (p 4)) +
      (term (p 1) (p 4) (p 7) + term (p 1) (p 4) (p 5) + term (p 7) (p 5) (p 1) + term (p 7) (p 5) (p 4) + orderTerm (p 7) (p 1) + orderTerm (p 5) (p 1) + orderTerm (p 7) (p 4) + orderTerm (p 5) (p 4)) +
      (term (p 1) (p 2) (p 6) + term (p 1) (p 2) (p 3) + term (p 6) (p 3) (p 1) + term (p 6) (p 3) (p 2) + orderTerm (p 6) (p 1) + orderTerm (p 3) (p 1) + orderTerm (p 6) (p 2) + orderTerm (p 3) (p 2)) +
      (term (p 2) (p 5) (p 6) + term (p 2) (p 5) (p 3) + term (p 6) (p 3) (p 2) + term (p 6) (p 3) (p 5) + orderTerm (p 6) (p 2) + orderTerm (p 3) (p 2) + orderTerm (p 6) (p 5) + orderTerm (p 3) (p 5)) +
      (term (p 1) (p 2) (p 6) + term (p 1) (p 2) (p 4) + term (p 6) (p 4) (p 1) + term (p 6) (p 4) (p 2) + orderTerm (p 6) (p 1) + orderTerm (p 4) (p 1) + orderTerm (p 6) (p 2) + orderTerm (p 4) (p 2)) +
      (term (p 2) (p 5) (p 6) + term (p 2) (p 5) (p 4) + term (p 6) (p 4) (p 2) + term (p 6) (p 4) (p 5) + orderTerm (p 6) (p 2) + orderTerm (p 4) (p 2) + orderTerm (p 6) (p 5) + orderTerm (p 4) (p 5)) +
      (term (p 1) (p 2) (p 7) + term (p 1) (p 2) (p 3) + term (p 7) (p 3) (p 1) + term (p 7) (p 3) (p 2) + orderTerm (p 7) (p 1) + orderTerm (p 3) (p 1) + orderTerm (p 7) (p 2) + orderTerm (p 3) (p 2)) +
      (term (p 2) (p 5) (p 7) + term (p 2) (p 5) (p 3) + term (p 7) (p 3) (p 2) + term (p 7) (p 3) (p 5) + orderTerm (p 7) (p 2) + orderTerm (p 3) (p 2) + orderTerm (p 7) (p 5) + orderTerm (p 3) (p 5)) +
      (term (p 1) (p 2) (p 7) + term (p 1) (p 2) (p 4) + term (p 7) (p 4) (p 1) + term (p 7) (p 4) (p 2) + orderTerm (p 7) (p 1) + orderTerm (p 4) (p 1) + orderTerm (p 7) (p 2) + orderTerm (p 4) (p 2)) +
      (term (p 2) (p 5) (p 7) + term (p 2) (p 5) (p 4) + term (p 7) (p 4) (p 2) + term (p 7) (p 4) (p 5) + orderTerm (p 7) (p 2) + orderTerm (p 4) (p 2) + orderTerm (p 7) (p 5) + orderTerm (p 4) (p 5)) +
      (term (p 6) (p 3) (p 7) + term (p 6) (p 3) (p 4) + term (p 7) (p 4) (p 6) + term (p 7) (p 4) (p 3) + orderTerm (p 7) (p 6) + orderTerm (p 4) (p 6) + orderTerm (p 7) (p 3) + orderTerm (p 4) (p 3)) +
      (term (p 6) (p 3) (p 7) + term (p 6) (p 3) (p 5) + term (p 7) (p 5) (p 6) + term (p 7) (p 5) (p 3) + orderTerm (p 7) (p 6) + orderTerm (p 5) (p 6) + orderTerm (p 7) (p 3) + orderTerm (p 5) (p 3)) +
      (term (p 6) (p 4) (p 7) + term (p 6) (p 4) (p 3) + term (p 7) (p 3) (p 6) + term (p 7) (p 3) (p 4) + orderTerm (p 7) (p 6) + orderTerm (p 3) (p 6) + orderTerm (p 7) (p 4) + orderTerm (p 3) (p 4)) +
      (term (p 6) (p 4) (p 7) + term (p 6) (p 4) (p 5) + term (p 7) (p 5) (p 6) + term (p 7) (p 5) (p 4) + orderTerm (p 7) (p 6) + orderTerm (p 5) (p 6) + orderTerm (p 7) (p 4) + orderTerm (p 5) (p 4)) +
      (term (p 6) (p 5) (p 7) + term (p 6) (p 5) (p 3) + term (p 7) (p 3) (p 6) + term (p 7) (p 3) (p 5) + orderTerm (p 7) (p 6) + orderTerm (p 3) (p 6) + orderTerm (p 7) (p 5) + orderTerm (p 3) (p 5)) +
      (term (p 6) (p 5) (p 7) + term (p 6) (p 5) (p 4) + term (p 7) (p 4) (p 6) + term (p 7) (p 4) (p 5) + orderTerm (p 7) (p 6) + orderTerm (p 4) (p 6) + orderTerm (p 7) (p 5) + orderTerm (p 4) (p 5))=0 := by
    simp only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,add_zero]
  have grouped :
      (term (p 1) (p 8) (p 6) + term (p 1) (p 8) (p 4) + term (p 6) (p 4) (p 1) + term (p 6) (p 4) (p 8) + orderTerm (p 6) (p 1) + orderTerm (p 4) (p 1) + orderTerm (p 6) (p 8) + orderTerm (p 4) (p 8)) +
      (term (p 8) (p 0) (p 6) + term (p 8) (p 0) (p 4) + term (p 6) (p 4) (p 8) + term (p 6) (p 4) (p 0) + orderTerm (p 6) (p 8) + orderTerm (p 4) (p 8) + orderTerm (p 6) (p 0) + orderTerm (p 4) (p 0)) +
      (term (p 0) (p 3) (p 6) + term (p 0) (p 3) (p 4) + term (p 6) (p 4) (p 0) + term (p 6) (p 4) (p 3) + orderTerm (p 6) (p 0) + orderTerm (p 4) (p 0) + orderTerm (p 6) (p 3) + orderTerm (p 4) (p 3)) +
      (term (p 1) (p 8) (p 6) + term (p 1) (p 8) (p 5) + term (p 6) (p 5) (p 1) + term (p 6) (p 5) (p 8) + orderTerm (p 6) (p 1) + orderTerm (p 5) (p 1) + orderTerm (p 6) (p 8) + orderTerm (p 5) (p 8)) +
      (term (p 8) (p 0) (p 6) + term (p 8) (p 0) (p 5) + term (p 6) (p 5) (p 8) + term (p 6) (p 5) (p 0) + orderTerm (p 6) (p 8) + orderTerm (p 5) (p 8) + orderTerm (p 6) (p 0) + orderTerm (p 5) (p 0)) +
      (term (p 0) (p 3) (p 6) + term (p 0) (p 3) (p 5) + term (p 6) (p 5) (p 0) + term (p 6) (p 5) (p 3) + orderTerm (p 6) (p 0) + orderTerm (p 5) (p 0) + orderTerm (p 6) (p 3) + orderTerm (p 5) (p 3)) +
      (term (p 1) (p 8) (p 7) + term (p 1) (p 8) (p 4) + term (p 7) (p 4) (p 1) + term (p 7) (p 4) (p 8) + orderTerm (p 7) (p 1) + orderTerm (p 4) (p 1) + orderTerm (p 7) (p 8) + orderTerm (p 4) (p 8)) +
      (term (p 8) (p 0) (p 7) + term (p 8) (p 0) (p 4) + term (p 7) (p 4) (p 8) + term (p 7) (p 4) (p 0) + orderTerm (p 7) (p 8) + orderTerm (p 4) (p 8) + orderTerm (p 7) (p 0) + orderTerm (p 4) (p 0)) +
      (term (p 0) (p 3) (p 7) + term (p 0) (p 3) (p 4) + term (p 7) (p 4) (p 0) + term (p 7) (p 4) (p 3) + orderTerm (p 7) (p 0) + orderTerm (p 4) (p 0) + orderTerm (p 7) (p 3) + orderTerm (p 4) (p 3)) +
      (term (p 1) (p 8) (p 7) + term (p 1) (p 8) (p 5) + term (p 7) (p 5) (p 1) + term (p 7) (p 5) (p 8) + orderTerm (p 7) (p 1) + orderTerm (p 5) (p 1) + orderTerm (p 7) (p 8) + orderTerm (p 5) (p 8)) +
      (term (p 8) (p 0) (p 7) + term (p 8) (p 0) (p 5) + term (p 7) (p 5) (p 8) + term (p 7) (p 5) (p 0) + orderTerm (p 7) (p 8) + orderTerm (p 5) (p 8) + orderTerm (p 7) (p 0) + orderTerm (p 5) (p 0)) +
      (term (p 0) (p 3) (p 7) + term (p 0) (p 3) (p 5) + term (p 7) (p 5) (p 0) + term (p 7) (p 5) (p 3) + orderTerm (p 7) (p 0) + orderTerm (p 5) (p 0) + orderTerm (p 7) (p 3) + orderTerm (p 5) (p 3)) +
      (term (p 1) (p 4) (p 6) + term (p 1) (p 4) (p 3) + term (p 6) (p 3) (p 1) + term (p 6) (p 3) (p 4) + orderTerm (p 6) (p 1) + orderTerm (p 3) (p 1) + orderTerm (p 6) (p 4) + orderTerm (p 3) (p 4)) +
      (term (p 1) (p 4) (p 6) + term (p 1) (p 4) (p 5) + term (p 6) (p 5) (p 1) + term (p 6) (p 5) (p 4) + orderTerm (p 6) (p 1) + orderTerm (p 5) (p 1) + orderTerm (p 6) (p 4) + orderTerm (p 5) (p 4)) +
      (term (p 1) (p 4) (p 7) + term (p 1) (p 4) (p 3) + term (p 7) (p 3) (p 1) + term (p 7) (p 3) (p 4) + orderTerm (p 7) (p 1) + orderTerm (p 3) (p 1) + orderTerm (p 7) (p 4) + orderTerm (p 3) (p 4)) +
      (term (p 1) (p 4) (p 7) + term (p 1) (p 4) (p 5) + term (p 7) (p 5) (p 1) + term (p 7) (p 5) (p 4) + orderTerm (p 7) (p 1) + orderTerm (p 5) (p 1) + orderTerm (p 7) (p 4) + orderTerm (p 5) (p 4)) +
      (term (p 1) (p 2) (p 6) + term (p 1) (p 2) (p 3) + term (p 6) (p 3) (p 1) + term (p 6) (p 3) (p 2) + orderTerm (p 6) (p 1) + orderTerm (p 3) (p 1) + orderTerm (p 6) (p 2) + orderTerm (p 3) (p 2)) +
      (term (p 2) (p 5) (p 6) + term (p 2) (p 5) (p 3) + term (p 6) (p 3) (p 2) + term (p 6) (p 3) (p 5) + orderTerm (p 6) (p 2) + orderTerm (p 3) (p 2) + orderTerm (p 6) (p 5) + orderTerm (p 3) (p 5)) +
      (term (p 1) (p 2) (p 6) + term (p 1) (p 2) (p 4) + term (p 6) (p 4) (p 1) + term (p 6) (p 4) (p 2) + orderTerm (p 6) (p 1) + orderTerm (p 4) (p 1) + orderTerm (p 6) (p 2) + orderTerm (p 4) (p 2)) +
      (term (p 2) (p 5) (p 6) + term (p 2) (p 5) (p 4) + term (p 6) (p 4) (p 2) + term (p 6) (p 4) (p 5) + orderTerm (p 6) (p 2) + orderTerm (p 4) (p 2) + orderTerm (p 6) (p 5) + orderTerm (p 4) (p 5)) +
      (term (p 1) (p 2) (p 7) + term (p 1) (p 2) (p 3) + term (p 7) (p 3) (p 1) + term (p 7) (p 3) (p 2) + orderTerm (p 7) (p 1) + orderTerm (p 3) (p 1) + orderTerm (p 7) (p 2) + orderTerm (p 3) (p 2)) +
      (term (p 2) (p 5) (p 7) + term (p 2) (p 5) (p 3) + term (p 7) (p 3) (p 2) + term (p 7) (p 3) (p 5) + orderTerm (p 7) (p 2) + orderTerm (p 3) (p 2) + orderTerm (p 7) (p 5) + orderTerm (p 3) (p 5)) +
      (term (p 1) (p 2) (p 7) + term (p 1) (p 2) (p 4) + term (p 7) (p 4) (p 1) + term (p 7) (p 4) (p 2) + orderTerm (p 7) (p 1) + orderTerm (p 4) (p 1) + orderTerm (p 7) (p 2) + orderTerm (p 4) (p 2)) +
      (term (p 2) (p 5) (p 7) + term (p 2) (p 5) (p 4) + term (p 7) (p 4) (p 2) + term (p 7) (p 4) (p 5) + orderTerm (p 7) (p 2) + orderTerm (p 4) (p 2) + orderTerm (p 7) (p 5) + orderTerm (p 4) (p 5)) +
      (term (p 6) (p 3) (p 7) + term (p 6) (p 3) (p 4) + term (p 7) (p 4) (p 6) + term (p 7) (p 4) (p 3) + orderTerm (p 7) (p 6) + orderTerm (p 4) (p 6) + orderTerm (p 7) (p 3) + orderTerm (p 4) (p 3)) +
      (term (p 6) (p 3) (p 7) + term (p 6) (p 3) (p 5) + term (p 7) (p 5) (p 6) + term (p 7) (p 5) (p 3) + orderTerm (p 7) (p 6) + orderTerm (p 5) (p 6) + orderTerm (p 7) (p 3) + orderTerm (p 5) (p 3)) +
      (term (p 6) (p 4) (p 7) + term (p 6) (p 4) (p 3) + term (p 7) (p 3) (p 6) + term (p 7) (p 3) (p 4) + orderTerm (p 7) (p 6) + orderTerm (p 3) (p 6) + orderTerm (p 7) (p 4) + orderTerm (p 3) (p 4)) +
      (term (p 6) (p 4) (p 7) + term (p 6) (p 4) (p 5) + term (p 7) (p 5) (p 6) + term (p 7) (p 5) (p 4) + orderTerm (p 7) (p 6) + orderTerm (p 5) (p 6) + orderTerm (p 7) (p 4) + orderTerm (p 5) (p 4)) +
      (term (p 6) (p 5) (p 7) + term (p 6) (p 5) (p 3) + term (p 7) (p 3) (p 6) + term (p 7) (p 3) (p 5) + orderTerm (p 7) (p 6) + orderTerm (p 3) (p 6) + orderTerm (p 7) (p 5) + orderTerm (p 3) (p 5)) +
      (term (p 6) (p 5) (p 7) + term (p 6) (p 5) (p 4) + term (p 7) (p 4) (p 6) + term (p 7) (p 4) (p 5) + orderTerm (p 7) (p 6) + orderTerm (p 4) (p 6) + orderTerm (p 7) (p 5) + orderTerm (p 4) (p 5))=
      (term (p 0) (p 3) (p 4) + term (p 0) (p 3) (p 4)) +
      (term (p 0) (p 3) (p 5) + term (p 0) (p 3) (p 5)) +
      (term (p 0) (p 3) (p 6) + term (p 0) (p 3) (p 6)) +
      (term (p 0) (p 3) (p 7) + term (p 0) (p 3) (p 7)) +
      (term (p 1) (p 2) (p 3) + term (p 1) (p 2) (p 3)) +
      (term (p 1) (p 2) (p 4) + term (p 1) (p 2) (p 4)) +
      (term (p 1) (p 2) (p 6) + term (p 1) (p 2) (p 6)) +
      (term (p 1) (p 2) (p 7) + term (p 1) (p 2) (p 7)) +
      (term (p 1) (p 4) (p 3) + term (p 1) (p 4) (p 3)) +
      (term (p 1) (p 4) (p 5) + term (p 1) (p 4) (p 5)) +
      (term (p 1) (p 4) (p 6) + term (p 1) (p 4) (p 6)) +
      (term (p 1) (p 4) (p 7) + term (p 1) (p 4) (p 7)) +
      (term (p 1) (p 8) (p 4) + term (p 1) (p 8) (p 4)) +
      (term (p 1) (p 8) (p 5) + term (p 1) (p 8) (p 5)) +
      (term (p 1) (p 8) (p 6) + term (p 1) (p 8) (p 6)) +
      (term (p 1) (p 8) (p 7) + term (p 1) (p 8) (p 7)) +
      (term (p 2) (p 5) (p 3) + term (p 2) (p 5) (p 3)) +
      (term (p 2) (p 5) (p 4) + term (p 2) (p 5) (p 4)) +
      (term (p 2) (p 5) (p 6) + term (p 2) (p 5) (p 6)) +
      (term (p 2) (p 5) (p 7) + term (p 2) (p 5) (p 7)) +
      (term (p 6) (p 3) (p 1) + term (p 6) (p 3) (p 1)) +
      (term (p 6) (p 3) (p 2) + term (p 6) (p 3) (p 2)) +
      (term (p 6) (p 3) (p 4) + term (p 6) (p 3) (p 4)) +
      (term (p 6) (p 3) (p 5) + term (p 6) (p 3) (p 5)) +
      (term (p 6) (p 3) (p 7) + term (p 6) (p 3) (p 7)) +
      (term (p 6) (p 4) (p 0) + term (p 6) (p 4) (p 0)) +
      (term (p 6) (p 4) (p 1) + term (p 6) (p 4) (p 1)) +
      (term (p 6) (p 4) (p 2) + term (p 6) (p 4) (p 2)) +
      (term (p 6) (p 4) (p 3) + term (p 6) (p 4) (p 3)) +
      (term (p 6) (p 4) (p 5) + term (p 6) (p 4) (p 5)) +
      (term (p 6) (p 4) (p 7) + term (p 6) (p 4) (p 7)) +
      (term (p 6) (p 4) (p 8) + term (p 6) (p 4) (p 8)) +
      (term (p 6) (p 5) (p 0) + term (p 6) (p 5) (p 0)) +
      (term (p 6) (p 5) (p 1) + term (p 6) (p 5) (p 1)) +
      (term (p 6) (p 5) (p 3) + term (p 6) (p 5) (p 3)) +
      (term (p 6) (p 5) (p 4) + term (p 6) (p 5) (p 4)) +
      (term (p 6) (p 5) (p 7) + term (p 6) (p 5) (p 7)) +
      (term (p 6) (p 5) (p 8) + term (p 6) (p 5) (p 8)) +
      (term (p 7) (p 3) (p 1) + term (p 7) (p 3) (p 1)) +
      (term (p 7) (p 3) (p 2) + term (p 7) (p 3) (p 2)) +
      (term (p 7) (p 3) (p 4) + term (p 7) (p 3) (p 4)) +
      (term (p 7) (p 3) (p 5) + term (p 7) (p 3) (p 5)) +
      (term (p 7) (p 3) (p 6) + term (p 7) (p 3) (p 6)) +
      (term (p 7) (p 4) (p 0) + term (p 7) (p 4) (p 0)) +
      (term (p 7) (p 4) (p 1) + term (p 7) (p 4) (p 1)) +
      (term (p 7) (p 4) (p 2) + term (p 7) (p 4) (p 2)) +
      (term (p 7) (p 4) (p 3) + term (p 7) (p 4) (p 3)) +
      (term (p 7) (p 4) (p 5) + term (p 7) (p 4) (p 5)) +
      (term (p 7) (p 4) (p 6) + term (p 7) (p 4) (p 6)) +
      (term (p 7) (p 4) (p 8) + term (p 7) (p 4) (p 8)) +
      (term (p 7) (p 5) (p 0) + term (p 7) (p 5) (p 0)) +
      (term (p 7) (p 5) (p 1) + term (p 7) (p 5) (p 1)) +
      (term (p 7) (p 5) (p 3) + term (p 7) (p 5) (p 3)) +
      (term (p 7) (p 5) (p 4) + term (p 7) (p 5) (p 4)) +
      (term (p 7) (p 5) (p 6) + term (p 7) (p 5) (p 6)) +
      (term (p 7) (p 5) (p 8) + term (p 7) (p 5) (p 8)) +
      (term (p 8) (p 0) (p 4) + term (p 8) (p 0) (p 4)) +
      (term (p 8) (p 0) (p 5) + term (p 8) (p 0) (p 5)) +
      (term (p 8) (p 0) (p 6) + term (p 8) (p 0) (p 6)) +
      (term (p 8) (p 0) (p 7) + term (p 8) (p 0) (p 7)) +
      (orderTerm (p 3) (p 1) + orderTerm (p 3) (p 1)) +
      (orderTerm (p 3) (p 1) + orderTerm (p 3) (p 1)) +
      (orderTerm (p 3) (p 2) + orderTerm (p 3) (p 2)) +
      (orderTerm (p 3) (p 2) + orderTerm (p 3) (p 2)) +
      (orderTerm (p 3) (p 4) + orderTerm (p 3) (p 4)) +
      (orderTerm (p 3) (p 5) + orderTerm (p 3) (p 5)) +
      (orderTerm (p 3) (p 6) + orderTerm (p 3) (p 6)) +
      (orderTerm (p 4) (p 0) + orderTerm (p 4) (p 0)) +
      (orderTerm (p 4) (p 0) + orderTerm (p 4) (p 0)) +
      (orderTerm (p 4) (p 1) + orderTerm (p 4) (p 1)) +
      (orderTerm (p 4) (p 1) + orderTerm (p 4) (p 1)) +
      (orderTerm (p 4) (p 2) + orderTerm (p 4) (p 2)) +
      (orderTerm (p 4) (p 2) + orderTerm (p 4) (p 2)) +
      (orderTerm (p 4) (p 3) + orderTerm (p 4) (p 3)) +
      (orderTerm (p 4) (p 5) + orderTerm (p 4) (p 5)) +
      (orderTerm (p 4) (p 6) + orderTerm (p 4) (p 6)) +
      (orderTerm (p 4) (p 8) + orderTerm (p 4) (p 8)) +
      (orderTerm (p 4) (p 8) + orderTerm (p 4) (p 8)) +
      (orderTerm (p 5) (p 0) + orderTerm (p 5) (p 0)) +
      (orderTerm (p 5) (p 0) + orderTerm (p 5) (p 0)) +
      (orderTerm (p 5) (p 1) + orderTerm (p 5) (p 1)) +
      (orderTerm (p 5) (p 1) + orderTerm (p 5) (p 1)) +
      (orderTerm (p 5) (p 3) + orderTerm (p 5) (p 3)) +
      (orderTerm (p 5) (p 4) + orderTerm (p 5) (p 4)) +
      (orderTerm (p 5) (p 6) + orderTerm (p 5) (p 6)) +
      (orderTerm (p 5) (p 8) + orderTerm (p 5) (p 8)) +
      (orderTerm (p 5) (p 8) + orderTerm (p 5) (p 8)) +
      (orderTerm (p 6) (p 0) + orderTerm (p 6) (p 0)) +
      (orderTerm (p 6) (p 0) + orderTerm (p 6) (p 0)) +
      (orderTerm (p 6) (p 1) + orderTerm (p 6) (p 1)) +
      (orderTerm (p 6) (p 1) + orderTerm (p 6) (p 1)) +
      (orderTerm (p 6) (p 1) + orderTerm (p 6) (p 1)) +
      (orderTerm (p 6) (p 2) + orderTerm (p 6) (p 2)) +
      (orderTerm (p 6) (p 2) + orderTerm (p 6) (p 2)) +
      (orderTerm (p 6) (p 3) + orderTerm (p 6) (p 3)) +
      (orderTerm (p 6) (p 4) + orderTerm (p 6) (p 4)) +
      (orderTerm (p 6) (p 5) + orderTerm (p 6) (p 5)) +
      (orderTerm (p 6) (p 8) + orderTerm (p 6) (p 8)) +
      (orderTerm (p 6) (p 8) + orderTerm (p 6) (p 8)) +
      (orderTerm (p 7) (p 0) + orderTerm (p 7) (p 0)) +
      (orderTerm (p 7) (p 0) + orderTerm (p 7) (p 0)) +
      (orderTerm (p 7) (p 1) + orderTerm (p 7) (p 1)) +
      (orderTerm (p 7) (p 1) + orderTerm (p 7) (p 1)) +
      (orderTerm (p 7) (p 1) + orderTerm (p 7) (p 1)) +
      (orderTerm (p 7) (p 2) + orderTerm (p 7) (p 2)) +
      (orderTerm (p 7) (p 2) + orderTerm (p 7) (p 2)) +
      (orderTerm (p 7) (p 3) + orderTerm (p 7) (p 3)) +
      (orderTerm (p 7) (p 3) + orderTerm (p 7) (p 3)) +
      (orderTerm (p 7) (p 4) + orderTerm (p 7) (p 4)) +
      (orderTerm (p 7) (p 4) + orderTerm (p 7) (p 4)) +
      (orderTerm (p 7) (p 5) + orderTerm (p 7) (p 5)) +
      (orderTerm (p 7) (p 5) + orderTerm (p 7) (p 5)) +
      (orderTerm (p 7) (p 6) + orderTerm (p 7) (p 6)) +
      (orderTerm (p 7) (p 6) + orderTerm (p 7) (p 6)) +
      (orderTerm (p 7) (p 6) + orderTerm (p 7) (p 6)) +
      (orderTerm (p 7) (p 8) + orderTerm (p 7) (p 8)) +
      (orderTerm (p 7) (p 8) + orderTerm (p 7) (p 8)) +
      (orderTerm (p 3) (p 4) + orderTerm (p 4) (p 3)) +
      (orderTerm (p 3) (p 5) + orderTerm (p 5) (p 3)) +
      (orderTerm (p 4) (p 5) + orderTerm (p 5) (p 4)) := by
    ac_rfl
  have twice : (2:F)=0 := by decide
  have dup (x : F) : x+x=0 := by rw [←two_mul,twice,zero_mul]
  rw [grouped] at allPairs
  simp only [dup,zero_add,add_zero,r0,r1,r2] at allPairs
  exact (by decide : (1:F)+1+1≠0) allPairs
#print axioms no_model_0

theorem no_model_2 (plane : HasIndependentEdgeDrawing (model 2)) : False := by
  obtain ⟨p,inj,disjoint⟩ := drawing_distinct_x (model 2) (by decide) plane
  have neq (a b : V) (h : a≠b) : (p a).1≠(p b).1 := fun r=>h (inj r)
  have no (a b c d : V) (A : a≠b) (B : c≠d)
      (AC : a≠c) (AD : a≠d) (BC : b≠c) (BD : b≠d)
      (AB : (model 2).Adj a b) (CD : (model 2).Adj c d) :
      term (p a) (p b) (p c)+term (p a) (p b) (p d)+term (p c) (p d) (p a)+term (p c) (p d) (p b)+
      orderTerm (p c) (p a)+orderTerm (p d) (p a)+orderTerm (p c) (p b)+orderTerm (p d) (p b)=0 := by
    have H := independent_pair (p a) (p b) (p c) (p d) (neq _ _ A) (neq _ _ B)
      (neq _ _ AC) (neq _ _ AD) (neq _ _ BC) (neq _ _ BD) (disjoint _ _ _ _ AB CD AC AD BC BD)
    rw [inter_order _ _ _ (neq _ _ AC.symm) (neq _ _ AD.symm),
      inter_order _ _ _ (neq _ _ BC.symm) (neq _ _ BD.symm)] at H
    simpa only [add_assoc] using H
  have h0 := no 0 8 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 := no 8 1 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := no 0 8 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 := no 8 1 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 := no 0 8 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 := no 8 1 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6 := no 0 8 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7 := no 8 1 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8 := no 0 3 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h9 := no 0 3 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10 := no 0 3 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11 := no 0 3 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12 := no 0 3 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13 := no 0 2 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h14 := no 2 6 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h15 := no 0 2 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h16 := no 2 6 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h17 := no 0 2 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h18 := no 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h19 := no 2 6 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h20 := no 2 6 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h21 := no 0 2 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h22 := no 2 6 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h23 := no 5 1 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h24 := no 5 1 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h25 := no 5 3 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h26 := no 5 3 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h27 := no 5 3 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h28 := no 5 6 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h29 := no 5 6 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h30 := no 5 6 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r0 := order_swap (p 1) (p 3) (neq 1 3 (by decide))
  have r1 := order_swap (p 1) (p 6) (neq 1 6 (by decide))
  have r2 := order_swap (p 3) (p 6) (neq 3 6 (by decide))
  have allPairs :
      (term (p 0) (p 8) (p 5) + term (p 0) (p 8) (p 3) + term (p 5) (p 3) (p 0) + term (p 5) (p 3) (p 8) + orderTerm (p 5) (p 0) + orderTerm (p 3) (p 0) + orderTerm (p 5) (p 8) + orderTerm (p 3) (p 8)) +
      (term (p 8) (p 1) (p 5) + term (p 8) (p 1) (p 3) + term (p 5) (p 3) (p 8) + term (p 5) (p 3) (p 1) + orderTerm (p 5) (p 8) + orderTerm (p 3) (p 8) + orderTerm (p 5) (p 1) + orderTerm (p 3) (p 1)) +
      (term (p 0) (p 8) (p 5) + term (p 0) (p 8) (p 6) + term (p 5) (p 6) (p 0) + term (p 5) (p 6) (p 8) + orderTerm (p 5) (p 0) + orderTerm (p 6) (p 0) + orderTerm (p 5) (p 8) + orderTerm (p 6) (p 8)) +
      (term (p 8) (p 1) (p 5) + term (p 8) (p 1) (p 6) + term (p 5) (p 6) (p 8) + term (p 5) (p 6) (p 1) + orderTerm (p 5) (p 8) + orderTerm (p 6) (p 8) + orderTerm (p 5) (p 1) + orderTerm (p 6) (p 1)) +
      (term (p 0) (p 8) (p 7) + term (p 0) (p 8) (p 3) + term (p 7) (p 3) (p 0) + term (p 7) (p 3) (p 8) + orderTerm (p 7) (p 0) + orderTerm (p 3) (p 0) + orderTerm (p 7) (p 8) + orderTerm (p 3) (p 8)) +
      (term (p 8) (p 1) (p 7) + term (p 8) (p 1) (p 3) + term (p 7) (p 3) (p 8) + term (p 7) (p 3) (p 1) + orderTerm (p 7) (p 8) + orderTerm (p 3) (p 8) + orderTerm (p 7) (p 1) + orderTerm (p 3) (p 1)) +
      (term (p 0) (p 8) (p 7) + term (p 0) (p 8) (p 6) + term (p 7) (p 6) (p 0) + term (p 7) (p 6) (p 8) + orderTerm (p 7) (p 0) + orderTerm (p 6) (p 0) + orderTerm (p 7) (p 8) + orderTerm (p 6) (p 8)) +
      (term (p 8) (p 1) (p 7) + term (p 8) (p 1) (p 6) + term (p 7) (p 6) (p 8) + term (p 7) (p 6) (p 1) + orderTerm (p 7) (p 8) + orderTerm (p 6) (p 8) + orderTerm (p 7) (p 1) + orderTerm (p 6) (p 1)) +
      (term (p 0) (p 3) (p 5) + term (p 0) (p 3) (p 1) + term (p 5) (p 1) (p 0) + term (p 5) (p 1) (p 3) + orderTerm (p 5) (p 0) + orderTerm (p 1) (p 0) + orderTerm (p 5) (p 3) + orderTerm (p 1) (p 3)) +
      (term (p 0) (p 3) (p 5) + term (p 0) (p 3) (p 6) + term (p 5) (p 6) (p 0) + term (p 5) (p 6) (p 3) + orderTerm (p 5) (p 0) + orderTerm (p 6) (p 0) + orderTerm (p 5) (p 3) + orderTerm (p 6) (p 3)) +
      (term (p 0) (p 3) (p 7) + term (p 0) (p 3) (p 4) + term (p 7) (p 4) (p 0) + term (p 7) (p 4) (p 3) + orderTerm (p 7) (p 0) + orderTerm (p 4) (p 0) + orderTerm (p 7) (p 3) + orderTerm (p 4) (p 3)) +
      (term (p 0) (p 3) (p 4) + term (p 0) (p 3) (p 1) + term (p 4) (p 1) (p 0) + term (p 4) (p 1) (p 3) + orderTerm (p 4) (p 0) + orderTerm (p 1) (p 0) + orderTerm (p 4) (p 3) + orderTerm (p 1) (p 3)) +
      (term (p 0) (p 3) (p 7) + term (p 0) (p 3) (p 6) + term (p 7) (p 6) (p 0) + term (p 7) (p 6) (p 3) + orderTerm (p 7) (p 0) + orderTerm (p 6) (p 0) + orderTerm (p 7) (p 3) + orderTerm (p 6) (p 3)) +
      (term (p 0) (p 2) (p 5) + term (p 0) (p 2) (p 1) + term (p 5) (p 1) (p 0) + term (p 5) (p 1) (p 2) + orderTerm (p 5) (p 0) + orderTerm (p 1) (p 0) + orderTerm (p 5) (p 2) + orderTerm (p 1) (p 2)) +
      (term (p 2) (p 6) (p 5) + term (p 2) (p 6) (p 1) + term (p 5) (p 1) (p 2) + term (p 5) (p 1) (p 6) + orderTerm (p 5) (p 2) + orderTerm (p 1) (p 2) + orderTerm (p 5) (p 6) + orderTerm (p 1) (p 6)) +
      (term (p 0) (p 2) (p 5) + term (p 0) (p 2) (p 3) + term (p 5) (p 3) (p 0) + term (p 5) (p 3) (p 2) + orderTerm (p 5) (p 0) + orderTerm (p 3) (p 0) + orderTerm (p 5) (p 2) + orderTerm (p 3) (p 2)) +
      (term (p 2) (p 6) (p 5) + term (p 2) (p 6) (p 3) + term (p 5) (p 3) (p 2) + term (p 5) (p 3) (p 6) + orderTerm (p 5) (p 2) + orderTerm (p 3) (p 2) + orderTerm (p 5) (p 6) + orderTerm (p 3) (p 6)) +
      (term (p 0) (p 2) (p 7) + term (p 0) (p 2) (p 4) + term (p 7) (p 4) (p 0) + term (p 7) (p 4) (p 2) + orderTerm (p 7) (p 0) + orderTerm (p 4) (p 0) + orderTerm (p 7) (p 2) + orderTerm (p 4) (p 2)) +
      (term (p 0) (p 2) (p 4) + term (p 0) (p 2) (p 1) + term (p 4) (p 1) (p 0) + term (p 4) (p 1) (p 2) + orderTerm (p 4) (p 0) + orderTerm (p 1) (p 0) + orderTerm (p 4) (p 2) + orderTerm (p 1) (p 2)) +
      (term (p 2) (p 6) (p 7) + term (p 2) (p 6) (p 4) + term (p 7) (p 4) (p 2) + term (p 7) (p 4) (p 6) + orderTerm (p 7) (p 2) + orderTerm (p 4) (p 2) + orderTerm (p 7) (p 6) + orderTerm (p 4) (p 6)) +
      (term (p 2) (p 6) (p 4) + term (p 2) (p 6) (p 1) + term (p 4) (p 1) (p 2) + term (p 4) (p 1) (p 6) + orderTerm (p 4) (p 2) + orderTerm (p 1) (p 2) + orderTerm (p 4) (p 6) + orderTerm (p 1) (p 6)) +
      (term (p 0) (p 2) (p 7) + term (p 0) (p 2) (p 3) + term (p 7) (p 3) (p 0) + term (p 7) (p 3) (p 2) + orderTerm (p 7) (p 0) + orderTerm (p 3) (p 0) + orderTerm (p 7) (p 2) + orderTerm (p 3) (p 2)) +
      (term (p 2) (p 6) (p 7) + term (p 2) (p 6) (p 3) + term (p 7) (p 3) (p 2) + term (p 7) (p 3) (p 6) + orderTerm (p 7) (p 2) + orderTerm (p 3) (p 2) + orderTerm (p 7) (p 6) + orderTerm (p 3) (p 6)) +
      (term (p 5) (p 1) (p 7) + term (p 5) (p 1) (p 3) + term (p 7) (p 3) (p 5) + term (p 7) (p 3) (p 1) + orderTerm (p 7) (p 5) + orderTerm (p 3) (p 5) + orderTerm (p 7) (p 1) + orderTerm (p 3) (p 1)) +
      (term (p 5) (p 1) (p 7) + term (p 5) (p 1) (p 6) + term (p 7) (p 6) (p 5) + term (p 7) (p 6) (p 1) + orderTerm (p 7) (p 5) + orderTerm (p 6) (p 5) + orderTerm (p 7) (p 1) + orderTerm (p 6) (p 1)) +
      (term (p 5) (p 3) (p 7) + term (p 5) (p 3) (p 4) + term (p 7) (p 4) (p 5) + term (p 7) (p 4) (p 3) + orderTerm (p 7) (p 5) + orderTerm (p 4) (p 5) + orderTerm (p 7) (p 3) + orderTerm (p 4) (p 3)) +
      (term (p 5) (p 3) (p 4) + term (p 5) (p 3) (p 1) + term (p 4) (p 1) (p 5) + term (p 4) (p 1) (p 3) + orderTerm (p 4) (p 5) + orderTerm (p 1) (p 5) + orderTerm (p 4) (p 3) + orderTerm (p 1) (p 3)) +
      (term (p 5) (p 3) (p 7) + term (p 5) (p 3) (p 6) + term (p 7) (p 6) (p 5) + term (p 7) (p 6) (p 3) + orderTerm (p 7) (p 5) + orderTerm (p 6) (p 5) + orderTerm (p 7) (p 3) + orderTerm (p 6) (p 3)) +
      (term (p 5) (p 6) (p 7) + term (p 5) (p 6) (p 4) + term (p 7) (p 4) (p 5) + term (p 7) (p 4) (p 6) + orderTerm (p 7) (p 5) + orderTerm (p 4) (p 5) + orderTerm (p 7) (p 6) + orderTerm (p 4) (p 6)) +
      (term (p 5) (p 6) (p 4) + term (p 5) (p 6) (p 1) + term (p 4) (p 1) (p 5) + term (p 4) (p 1) (p 6) + orderTerm (p 4) (p 5) + orderTerm (p 1) (p 5) + orderTerm (p 4) (p 6) + orderTerm (p 1) (p 6)) +
      (term (p 5) (p 6) (p 7) + term (p 5) (p 6) (p 3) + term (p 7) (p 3) (p 5) + term (p 7) (p 3) (p 6) + orderTerm (p 7) (p 5) + orderTerm (p 3) (p 5) + orderTerm (p 7) (p 6) + orderTerm (p 3) (p 6))=0 := by
    simp only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,add_zero]
  have grouped :
      (term (p 0) (p 8) (p 5) + term (p 0) (p 8) (p 3) + term (p 5) (p 3) (p 0) + term (p 5) (p 3) (p 8) + orderTerm (p 5) (p 0) + orderTerm (p 3) (p 0) + orderTerm (p 5) (p 8) + orderTerm (p 3) (p 8)) +
      (term (p 8) (p 1) (p 5) + term (p 8) (p 1) (p 3) + term (p 5) (p 3) (p 8) + term (p 5) (p 3) (p 1) + orderTerm (p 5) (p 8) + orderTerm (p 3) (p 8) + orderTerm (p 5) (p 1) + orderTerm (p 3) (p 1)) +
      (term (p 0) (p 8) (p 5) + term (p 0) (p 8) (p 6) + term (p 5) (p 6) (p 0) + term (p 5) (p 6) (p 8) + orderTerm (p 5) (p 0) + orderTerm (p 6) (p 0) + orderTerm (p 5) (p 8) + orderTerm (p 6) (p 8)) +
      (term (p 8) (p 1) (p 5) + term (p 8) (p 1) (p 6) + term (p 5) (p 6) (p 8) + term (p 5) (p 6) (p 1) + orderTerm (p 5) (p 8) + orderTerm (p 6) (p 8) + orderTerm (p 5) (p 1) + orderTerm (p 6) (p 1)) +
      (term (p 0) (p 8) (p 7) + term (p 0) (p 8) (p 3) + term (p 7) (p 3) (p 0) + term (p 7) (p 3) (p 8) + orderTerm (p 7) (p 0) + orderTerm (p 3) (p 0) + orderTerm (p 7) (p 8) + orderTerm (p 3) (p 8)) +
      (term (p 8) (p 1) (p 7) + term (p 8) (p 1) (p 3) + term (p 7) (p 3) (p 8) + term (p 7) (p 3) (p 1) + orderTerm (p 7) (p 8) + orderTerm (p 3) (p 8) + orderTerm (p 7) (p 1) + orderTerm (p 3) (p 1)) +
      (term (p 0) (p 8) (p 7) + term (p 0) (p 8) (p 6) + term (p 7) (p 6) (p 0) + term (p 7) (p 6) (p 8) + orderTerm (p 7) (p 0) + orderTerm (p 6) (p 0) + orderTerm (p 7) (p 8) + orderTerm (p 6) (p 8)) +
      (term (p 8) (p 1) (p 7) + term (p 8) (p 1) (p 6) + term (p 7) (p 6) (p 8) + term (p 7) (p 6) (p 1) + orderTerm (p 7) (p 8) + orderTerm (p 6) (p 8) + orderTerm (p 7) (p 1) + orderTerm (p 6) (p 1)) +
      (term (p 0) (p 3) (p 5) + term (p 0) (p 3) (p 1) + term (p 5) (p 1) (p 0) + term (p 5) (p 1) (p 3) + orderTerm (p 5) (p 0) + orderTerm (p 1) (p 0) + orderTerm (p 5) (p 3) + orderTerm (p 1) (p 3)) +
      (term (p 0) (p 3) (p 5) + term (p 0) (p 3) (p 6) + term (p 5) (p 6) (p 0) + term (p 5) (p 6) (p 3) + orderTerm (p 5) (p 0) + orderTerm (p 6) (p 0) + orderTerm (p 5) (p 3) + orderTerm (p 6) (p 3)) +
      (term (p 0) (p 3) (p 7) + term (p 0) (p 3) (p 4) + term (p 7) (p 4) (p 0) + term (p 7) (p 4) (p 3) + orderTerm (p 7) (p 0) + orderTerm (p 4) (p 0) + orderTerm (p 7) (p 3) + orderTerm (p 4) (p 3)) +
      (term (p 0) (p 3) (p 4) + term (p 0) (p 3) (p 1) + term (p 4) (p 1) (p 0) + term (p 4) (p 1) (p 3) + orderTerm (p 4) (p 0) + orderTerm (p 1) (p 0) + orderTerm (p 4) (p 3) + orderTerm (p 1) (p 3)) +
      (term (p 0) (p 3) (p 7) + term (p 0) (p 3) (p 6) + term (p 7) (p 6) (p 0) + term (p 7) (p 6) (p 3) + orderTerm (p 7) (p 0) + orderTerm (p 6) (p 0) + orderTerm (p 7) (p 3) + orderTerm (p 6) (p 3)) +
      (term (p 0) (p 2) (p 5) + term (p 0) (p 2) (p 1) + term (p 5) (p 1) (p 0) + term (p 5) (p 1) (p 2) + orderTerm (p 5) (p 0) + orderTerm (p 1) (p 0) + orderTerm (p 5) (p 2) + orderTerm (p 1) (p 2)) +
      (term (p 2) (p 6) (p 5) + term (p 2) (p 6) (p 1) + term (p 5) (p 1) (p 2) + term (p 5) (p 1) (p 6) + orderTerm (p 5) (p 2) + orderTerm (p 1) (p 2) + orderTerm (p 5) (p 6) + orderTerm (p 1) (p 6)) +
      (term (p 0) (p 2) (p 5) + term (p 0) (p 2) (p 3) + term (p 5) (p 3) (p 0) + term (p 5) (p 3) (p 2) + orderTerm (p 5) (p 0) + orderTerm (p 3) (p 0) + orderTerm (p 5) (p 2) + orderTerm (p 3) (p 2)) +
      (term (p 2) (p 6) (p 5) + term (p 2) (p 6) (p 3) + term (p 5) (p 3) (p 2) + term (p 5) (p 3) (p 6) + orderTerm (p 5) (p 2) + orderTerm (p 3) (p 2) + orderTerm (p 5) (p 6) + orderTerm (p 3) (p 6)) +
      (term (p 0) (p 2) (p 7) + term (p 0) (p 2) (p 4) + term (p 7) (p 4) (p 0) + term (p 7) (p 4) (p 2) + orderTerm (p 7) (p 0) + orderTerm (p 4) (p 0) + orderTerm (p 7) (p 2) + orderTerm (p 4) (p 2)) +
      (term (p 0) (p 2) (p 4) + term (p 0) (p 2) (p 1) + term (p 4) (p 1) (p 0) + term (p 4) (p 1) (p 2) + orderTerm (p 4) (p 0) + orderTerm (p 1) (p 0) + orderTerm (p 4) (p 2) + orderTerm (p 1) (p 2)) +
      (term (p 2) (p 6) (p 7) + term (p 2) (p 6) (p 4) + term (p 7) (p 4) (p 2) + term (p 7) (p 4) (p 6) + orderTerm (p 7) (p 2) + orderTerm (p 4) (p 2) + orderTerm (p 7) (p 6) + orderTerm (p 4) (p 6)) +
      (term (p 2) (p 6) (p 4) + term (p 2) (p 6) (p 1) + term (p 4) (p 1) (p 2) + term (p 4) (p 1) (p 6) + orderTerm (p 4) (p 2) + orderTerm (p 1) (p 2) + orderTerm (p 4) (p 6) + orderTerm (p 1) (p 6)) +
      (term (p 0) (p 2) (p 7) + term (p 0) (p 2) (p 3) + term (p 7) (p 3) (p 0) + term (p 7) (p 3) (p 2) + orderTerm (p 7) (p 0) + orderTerm (p 3) (p 0) + orderTerm (p 7) (p 2) + orderTerm (p 3) (p 2)) +
      (term (p 2) (p 6) (p 7) + term (p 2) (p 6) (p 3) + term (p 7) (p 3) (p 2) + term (p 7) (p 3) (p 6) + orderTerm (p 7) (p 2) + orderTerm (p 3) (p 2) + orderTerm (p 7) (p 6) + orderTerm (p 3) (p 6)) +
      (term (p 5) (p 1) (p 7) + term (p 5) (p 1) (p 3) + term (p 7) (p 3) (p 5) + term (p 7) (p 3) (p 1) + orderTerm (p 7) (p 5) + orderTerm (p 3) (p 5) + orderTerm (p 7) (p 1) + orderTerm (p 3) (p 1)) +
      (term (p 5) (p 1) (p 7) + term (p 5) (p 1) (p 6) + term (p 7) (p 6) (p 5) + term (p 7) (p 6) (p 1) + orderTerm (p 7) (p 5) + orderTerm (p 6) (p 5) + orderTerm (p 7) (p 1) + orderTerm (p 6) (p 1)) +
      (term (p 5) (p 3) (p 7) + term (p 5) (p 3) (p 4) + term (p 7) (p 4) (p 5) + term (p 7) (p 4) (p 3) + orderTerm (p 7) (p 5) + orderTerm (p 4) (p 5) + orderTerm (p 7) (p 3) + orderTerm (p 4) (p 3)) +
      (term (p 5) (p 3) (p 4) + term (p 5) (p 3) (p 1) + term (p 4) (p 1) (p 5) + term (p 4) (p 1) (p 3) + orderTerm (p 4) (p 5) + orderTerm (p 1) (p 5) + orderTerm (p 4) (p 3) + orderTerm (p 1) (p 3)) +
      (term (p 5) (p 3) (p 7) + term (p 5) (p 3) (p 6) + term (p 7) (p 6) (p 5) + term (p 7) (p 6) (p 3) + orderTerm (p 7) (p 5) + orderTerm (p 6) (p 5) + orderTerm (p 7) (p 3) + orderTerm (p 6) (p 3)) +
      (term (p 5) (p 6) (p 7) + term (p 5) (p 6) (p 4) + term (p 7) (p 4) (p 5) + term (p 7) (p 4) (p 6) + orderTerm (p 7) (p 5) + orderTerm (p 4) (p 5) + orderTerm (p 7) (p 6) + orderTerm (p 4) (p 6)) +
      (term (p 5) (p 6) (p 4) + term (p 5) (p 6) (p 1) + term (p 4) (p 1) (p 5) + term (p 4) (p 1) (p 6) + orderTerm (p 4) (p 5) + orderTerm (p 1) (p 5) + orderTerm (p 4) (p 6) + orderTerm (p 1) (p 6)) +
      (term (p 5) (p 6) (p 7) + term (p 5) (p 6) (p 3) + term (p 7) (p 3) (p 5) + term (p 7) (p 3) (p 6) + orderTerm (p 7) (p 5) + orderTerm (p 3) (p 5) + orderTerm (p 7) (p 6) + orderTerm (p 3) (p 6))=
      (term (p 0) (p 2) (p 1) + term (p 0) (p 2) (p 1)) +
      (term (p 0) (p 2) (p 3) + term (p 0) (p 2) (p 3)) +
      (term (p 0) (p 2) (p 4) + term (p 0) (p 2) (p 4)) +
      (term (p 0) (p 2) (p 5) + term (p 0) (p 2) (p 5)) +
      (term (p 0) (p 2) (p 7) + term (p 0) (p 2) (p 7)) +
      (term (p 0) (p 3) (p 1) + term (p 0) (p 3) (p 1)) +
      (term (p 0) (p 3) (p 4) + term (p 0) (p 3) (p 4)) +
      (term (p 0) (p 3) (p 5) + term (p 0) (p 3) (p 5)) +
      (term (p 0) (p 3) (p 6) + term (p 0) (p 3) (p 6)) +
      (term (p 0) (p 3) (p 7) + term (p 0) (p 3) (p 7)) +
      (term (p 0) (p 8) (p 3) + term (p 0) (p 8) (p 3)) +
      (term (p 0) (p 8) (p 5) + term (p 0) (p 8) (p 5)) +
      (term (p 0) (p 8) (p 6) + term (p 0) (p 8) (p 6)) +
      (term (p 0) (p 8) (p 7) + term (p 0) (p 8) (p 7)) +
      (term (p 2) (p 6) (p 1) + term (p 2) (p 6) (p 1)) +
      (term (p 2) (p 6) (p 3) + term (p 2) (p 6) (p 3)) +
      (term (p 2) (p 6) (p 4) + term (p 2) (p 6) (p 4)) +
      (term (p 2) (p 6) (p 5) + term (p 2) (p 6) (p 5)) +
      (term (p 2) (p 6) (p 7) + term (p 2) (p 6) (p 7)) +
      (term (p 4) (p 1) (p 0) + term (p 4) (p 1) (p 0)) +
      (term (p 4) (p 1) (p 2) + term (p 4) (p 1) (p 2)) +
      (term (p 4) (p 1) (p 3) + term (p 4) (p 1) (p 3)) +
      (term (p 4) (p 1) (p 5) + term (p 4) (p 1) (p 5)) +
      (term (p 4) (p 1) (p 6) + term (p 4) (p 1) (p 6)) +
      (term (p 5) (p 1) (p 0) + term (p 5) (p 1) (p 0)) +
      (term (p 5) (p 1) (p 2) + term (p 5) (p 1) (p 2)) +
      (term (p 5) (p 1) (p 3) + term (p 5) (p 1) (p 3)) +
      (term (p 5) (p 1) (p 6) + term (p 5) (p 1) (p 6)) +
      (term (p 5) (p 1) (p 7) + term (p 5) (p 1) (p 7)) +
      (term (p 5) (p 3) (p 0) + term (p 5) (p 3) (p 0)) +
      (term (p 5) (p 3) (p 1) + term (p 5) (p 3) (p 1)) +
      (term (p 5) (p 3) (p 2) + term (p 5) (p 3) (p 2)) +
      (term (p 5) (p 3) (p 4) + term (p 5) (p 3) (p 4)) +
      (term (p 5) (p 3) (p 6) + term (p 5) (p 3) (p 6)) +
      (term (p 5) (p 3) (p 7) + term (p 5) (p 3) (p 7)) +
      (term (p 5) (p 3) (p 8) + term (p 5) (p 3) (p 8)) +
      (term (p 5) (p 6) (p 0) + term (p 5) (p 6) (p 0)) +
      (term (p 5) (p 6) (p 1) + term (p 5) (p 6) (p 1)) +
      (term (p 5) (p 6) (p 3) + term (p 5) (p 6) (p 3)) +
      (term (p 5) (p 6) (p 4) + term (p 5) (p 6) (p 4)) +
      (term (p 5) (p 6) (p 7) + term (p 5) (p 6) (p 7)) +
      (term (p 5) (p 6) (p 8) + term (p 5) (p 6) (p 8)) +
      (term (p 7) (p 3) (p 0) + term (p 7) (p 3) (p 0)) +
      (term (p 7) (p 3) (p 1) + term (p 7) (p 3) (p 1)) +
      (term (p 7) (p 3) (p 2) + term (p 7) (p 3) (p 2)) +
      (term (p 7) (p 3) (p 5) + term (p 7) (p 3) (p 5)) +
      (term (p 7) (p 3) (p 6) + term (p 7) (p 3) (p 6)) +
      (term (p 7) (p 3) (p 8) + term (p 7) (p 3) (p 8)) +
      (term (p 7) (p 4) (p 0) + term (p 7) (p 4) (p 0)) +
      (term (p 7) (p 4) (p 2) + term (p 7) (p 4) (p 2)) +
      (term (p 7) (p 4) (p 3) + term (p 7) (p 4) (p 3)) +
      (term (p 7) (p 4) (p 5) + term (p 7) (p 4) (p 5)) +
      (term (p 7) (p 4) (p 6) + term (p 7) (p 4) (p 6)) +
      (term (p 7) (p 6) (p 0) + term (p 7) (p 6) (p 0)) +
      (term (p 7) (p 6) (p 1) + term (p 7) (p 6) (p 1)) +
      (term (p 7) (p 6) (p 3) + term (p 7) (p 6) (p 3)) +
      (term (p 7) (p 6) (p 5) + term (p 7) (p 6) (p 5)) +
      (term (p 7) (p 6) (p 8) + term (p 7) (p 6) (p 8)) +
      (term (p 8) (p 1) (p 3) + term (p 8) (p 1) (p 3)) +
      (term (p 8) (p 1) (p 5) + term (p 8) (p 1) (p 5)) +
      (term (p 8) (p 1) (p 6) + term (p 8) (p 1) (p 6)) +
      (term (p 8) (p 1) (p 7) + term (p 8) (p 1) (p 7)) +
      (orderTerm (p 1) (p 0) + orderTerm (p 1) (p 0)) +
      (orderTerm (p 1) (p 0) + orderTerm (p 1) (p 0)) +
      (orderTerm (p 1) (p 2) + orderTerm (p 1) (p 2)) +
      (orderTerm (p 1) (p 2) + orderTerm (p 1) (p 2)) +
      (orderTerm (p 1) (p 3) + orderTerm (p 1) (p 3)) +
      (orderTerm (p 1) (p 5) + orderTerm (p 1) (p 5)) +
      (orderTerm (p 1) (p 6) + orderTerm (p 1) (p 6)) +
      (orderTerm (p 3) (p 0) + orderTerm (p 3) (p 0)) +
      (orderTerm (p 3) (p 0) + orderTerm (p 3) (p 0)) +
      (orderTerm (p 3) (p 1) + orderTerm (p 3) (p 1)) +
      (orderTerm (p 3) (p 2) + orderTerm (p 3) (p 2)) +
      (orderTerm (p 3) (p 2) + orderTerm (p 3) (p 2)) +
      (orderTerm (p 3) (p 5) + orderTerm (p 3) (p 5)) +
      (orderTerm (p 3) (p 6) + orderTerm (p 3) (p 6)) +
      (orderTerm (p 3) (p 8) + orderTerm (p 3) (p 8)) +
      (orderTerm (p 3) (p 8) + orderTerm (p 3) (p 8)) +
      (orderTerm (p 4) (p 0) + orderTerm (p 4) (p 0)) +
      (orderTerm (p 4) (p 0) + orderTerm (p 4) (p 0)) +
      (orderTerm (p 4) (p 2) + orderTerm (p 4) (p 2)) +
      (orderTerm (p 4) (p 2) + orderTerm (p 4) (p 2)) +
      (orderTerm (p 4) (p 3) + orderTerm (p 4) (p 3)) +
      (orderTerm (p 4) (p 3) + orderTerm (p 4) (p 3)) +
      (orderTerm (p 4) (p 5) + orderTerm (p 4) (p 5)) +
      (orderTerm (p 4) (p 5) + orderTerm (p 4) (p 5)) +
      (orderTerm (p 4) (p 6) + orderTerm (p 4) (p 6)) +
      (orderTerm (p 4) (p 6) + orderTerm (p 4) (p 6)) +
      (orderTerm (p 5) (p 0) + orderTerm (p 5) (p 0)) +
      (orderTerm (p 5) (p 0) + orderTerm (p 5) (p 0)) +
      (orderTerm (p 5) (p 0) + orderTerm (p 5) (p 0)) +
      (orderTerm (p 5) (p 1) + orderTerm (p 5) (p 1)) +
      (orderTerm (p 5) (p 2) + orderTerm (p 5) (p 2)) +
      (orderTerm (p 5) (p 2) + orderTerm (p 5) (p 2)) +
      (orderTerm (p 5) (p 3) + orderTerm (p 5) (p 3)) +
      (orderTerm (p 5) (p 6) + orderTerm (p 5) (p 6)) +
      (orderTerm (p 5) (p 8) + orderTerm (p 5) (p 8)) +
      (orderTerm (p 5) (p 8) + orderTerm (p 5) (p 8)) +
      (orderTerm (p 6) (p 0) + orderTerm (p 6) (p 0)) +
      (orderTerm (p 6) (p 0) + orderTerm (p 6) (p 0)) +
      (orderTerm (p 6) (p 1) + orderTerm (p 6) (p 1)) +
      (orderTerm (p 6) (p 3) + orderTerm (p 6) (p 3)) +
      (orderTerm (p 6) (p 5) + orderTerm (p 6) (p 5)) +
      (orderTerm (p 6) (p 8) + orderTerm (p 6) (p 8)) +
      (orderTerm (p 6) (p 8) + orderTerm (p 6) (p 8)) +
      (orderTerm (p 7) (p 0) + orderTerm (p 7) (p 0)) +
      (orderTerm (p 7) (p 0) + orderTerm (p 7) (p 0)) +
      (orderTerm (p 7) (p 0) + orderTerm (p 7) (p 0)) +
      (orderTerm (p 7) (p 1) + orderTerm (p 7) (p 1)) +
      (orderTerm (p 7) (p 1) + orderTerm (p 7) (p 1)) +
      (orderTerm (p 7) (p 2) + orderTerm (p 7) (p 2)) +
      (orderTerm (p 7) (p 2) + orderTerm (p 7) (p 2)) +
      (orderTerm (p 7) (p 3) + orderTerm (p 7) (p 3)) +
      (orderTerm (p 7) (p 3) + orderTerm (p 7) (p 3)) +
      (orderTerm (p 7) (p 5) + orderTerm (p 7) (p 5)) +
      (orderTerm (p 7) (p 5) + orderTerm (p 7) (p 5)) +
      (orderTerm (p 7) (p 5) + orderTerm (p 7) (p 5)) +
      (orderTerm (p 7) (p 6) + orderTerm (p 7) (p 6)) +
      (orderTerm (p 7) (p 6) + orderTerm (p 7) (p 6)) +
      (orderTerm (p 7) (p 8) + orderTerm (p 7) (p 8)) +
      (orderTerm (p 7) (p 8) + orderTerm (p 7) (p 8)) +
      (orderTerm (p 1) (p 3) + orderTerm (p 3) (p 1)) +
      (orderTerm (p 1) (p 6) + orderTerm (p 6) (p 1)) +
      (orderTerm (p 3) (p 6) + orderTerm (p 6) (p 3)) := by
    ac_rfl
  have twice : (2:F)=0 := by decide
  have dup (x : F) : x+x=0 := by rw [←two_mul,twice,zero_mul]
  rw [grouped] at allPairs
  simp only [dup,zero_add,add_zero,r0,r1,r2] at allPairs
  exact (by decide : (1:F)+1+1≠0) allPairs
#print axioms no_model_2

theorem no_model_3 (plane : HasIndependentEdgeDrawing (model 3)) : False := by
  obtain ⟨p,inj,disjoint⟩ := drawing_distinct_x (model 3) (by decide) plane
  have neq (a b : V) (h : a≠b) : (p a).1≠(p b).1 := fun r=>h (inj r)
  have no (a b c d : V) (A : a≠b) (B : c≠d)
      (AC : a≠c) (AD : a≠d) (BC : b≠c) (BD : b≠d)
      (AB : (model 3).Adj a b) (CD : (model 3).Adj c d) :
      term (p a) (p b) (p c)+term (p a) (p b) (p d)+term (p c) (p d) (p a)+term (p c) (p d) (p b)+
      orderTerm (p c) (p a)+orderTerm (p d) (p a)+orderTerm (p c) (p b)+orderTerm (p d) (p b)=0 := by
    have H := independent_pair (p a) (p b) (p c) (p d) (neq _ _ A) (neq _ _ B)
      (neq _ _ AC) (neq _ _ AD) (neq _ _ BC) (neq _ _ BD) (disjoint _ _ _ _ AB CD AC AD BC BD)
    rw [inter_order _ _ _ (neq _ _ AC.symm) (neq _ _ AD.symm),
      inter_order _ _ _ (neq _ _ BC.symm) (neq _ _ BD.symm)] at H
    simpa only [add_assoc] using H
  have h0 := no 1 8 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 := no 1 8 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := no 8 0 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 := no 8 0 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 := no 0 3 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 := no 0 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6 := no 1 8 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7 := no 8 0 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8 := no 0 3 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h9 := no 1 8 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10 := no 8 0 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11 := no 0 3 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12 := no 1 8 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13 := no 8 0 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h14 := no 0 3 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h15 := no 1 4 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h16 := no 1 4 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h17 := no 1 4 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h18 := no 1 4 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h19 := no 1 5 6 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h20 := no 1 5 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h21 := no 1 5 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h22 := no 1 5 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h23 := no 1 5 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h24 := no 6 3 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h25 := no 6 3 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h26 := no 6 2 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h27 := no 2 4 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h28 := no 6 2 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h29 := no 2 4 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h30 := no 6 5 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h31 := no 6 5 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r0 := order_swap (p 3) (p 4) (neq 3 4 (by decide))
  have r1 := order_swap (p 3) (p 5) (neq 3 5 (by decide))
  have r2 := order_swap (p 4) (p 5) (neq 4 5 (by decide))
  have allPairs :
      (term (p 1) (p 8) (p 6) + term (p 1) (p 8) (p 2) + term (p 6) (p 2) (p 1) + term (p 6) (p 2) (p 8) + orderTerm (p 6) (p 1) + orderTerm (p 2) (p 1) + orderTerm (p 6) (p 8) + orderTerm (p 2) (p 8)) +
      (term (p 1) (p 8) (p 2) + term (p 1) (p 8) (p 4) + term (p 2) (p 4) (p 1) + term (p 2) (p 4) (p 8) + orderTerm (p 2) (p 1) + orderTerm (p 4) (p 1) + orderTerm (p 2) (p 8) + orderTerm (p 4) (p 8)) +
      (term (p 8) (p 0) (p 6) + term (p 8) (p 0) (p 2) + term (p 6) (p 2) (p 8) + term (p 6) (p 2) (p 0) + orderTerm (p 6) (p 8) + orderTerm (p 2) (p 8) + orderTerm (p 6) (p 0) + orderTerm (p 2) (p 0)) +
      (term (p 8) (p 0) (p 2) + term (p 8) (p 0) (p 4) + term (p 2) (p 4) (p 8) + term (p 2) (p 4) (p 0) + orderTerm (p 2) (p 8) + orderTerm (p 4) (p 8) + orderTerm (p 2) (p 0) + orderTerm (p 4) (p 0)) +
      (term (p 0) (p 3) (p 6) + term (p 0) (p 3) (p 2) + term (p 6) (p 2) (p 0) + term (p 6) (p 2) (p 3) + orderTerm (p 6) (p 0) + orderTerm (p 2) (p 0) + orderTerm (p 6) (p 3) + orderTerm (p 2) (p 3)) +
      (term (p 0) (p 3) (p 2) + term (p 0) (p 3) (p 4) + term (p 2) (p 4) (p 0) + term (p 2) (p 4) (p 3) + orderTerm (p 2) (p 0) + orderTerm (p 4) (p 0) + orderTerm (p 2) (p 3) + orderTerm (p 4) (p 3)) +
      (term (p 1) (p 8) (p 6) + term (p 1) (p 8) (p 5) + term (p 6) (p 5) (p 1) + term (p 6) (p 5) (p 8) + orderTerm (p 6) (p 1) + orderTerm (p 5) (p 1) + orderTerm (p 6) (p 8) + orderTerm (p 5) (p 8)) +
      (term (p 8) (p 0) (p 6) + term (p 8) (p 0) (p 5) + term (p 6) (p 5) (p 8) + term (p 6) (p 5) (p 0) + orderTerm (p 6) (p 8) + orderTerm (p 5) (p 8) + orderTerm (p 6) (p 0) + orderTerm (p 5) (p 0)) +
      (term (p 0) (p 3) (p 6) + term (p 0) (p 3) (p 5) + term (p 6) (p 5) (p 0) + term (p 6) (p 5) (p 3) + orderTerm (p 6) (p 0) + orderTerm (p 5) (p 0) + orderTerm (p 6) (p 3) + orderTerm (p 5) (p 3)) +
      (term (p 1) (p 8) (p 7) + term (p 1) (p 8) (p 4) + term (p 7) (p 4) (p 1) + term (p 7) (p 4) (p 8) + orderTerm (p 7) (p 1) + orderTerm (p 4) (p 1) + orderTerm (p 7) (p 8) + orderTerm (p 4) (p 8)) +
      (term (p 8) (p 0) (p 7) + term (p 8) (p 0) (p 4) + term (p 7) (p 4) (p 8) + term (p 7) (p 4) (p 0) + orderTerm (p 7) (p 8) + orderTerm (p 4) (p 8) + orderTerm (p 7) (p 0) + orderTerm (p 4) (p 0)) +
      (term (p 0) (p 3) (p 7) + term (p 0) (p 3) (p 4) + term (p 7) (p 4) (p 0) + term (p 7) (p 4) (p 3) + orderTerm (p 7) (p 0) + orderTerm (p 4) (p 0) + orderTerm (p 7) (p 3) + orderTerm (p 4) (p 3)) +
      (term (p 1) (p 8) (p 7) + term (p 1) (p 8) (p 5) + term (p 7) (p 5) (p 1) + term (p 7) (p 5) (p 8) + orderTerm (p 7) (p 1) + orderTerm (p 5) (p 1) + orderTerm (p 7) (p 8) + orderTerm (p 5) (p 8)) +
      (term (p 8) (p 0) (p 7) + term (p 8) (p 0) (p 5) + term (p 7) (p 5) (p 8) + term (p 7) (p 5) (p 0) + orderTerm (p 7) (p 8) + orderTerm (p 5) (p 8) + orderTerm (p 7) (p 0) + orderTerm (p 5) (p 0)) +
      (term (p 0) (p 3) (p 7) + term (p 0) (p 3) (p 5) + term (p 7) (p 5) (p 0) + term (p 7) (p 5) (p 3) + orderTerm (p 7) (p 0) + orderTerm (p 5) (p 0) + orderTerm (p 7) (p 3) + orderTerm (p 5) (p 3)) +
      (term (p 1) (p 4) (p 6) + term (p 1) (p 4) (p 3) + term (p 6) (p 3) (p 1) + term (p 6) (p 3) (p 4) + orderTerm (p 6) (p 1) + orderTerm (p 3) (p 1) + orderTerm (p 6) (p 4) + orderTerm (p 3) (p 4)) +
      (term (p 1) (p 4) (p 6) + term (p 1) (p 4) (p 5) + term (p 6) (p 5) (p 1) + term (p 6) (p 5) (p 4) + orderTerm (p 6) (p 1) + orderTerm (p 5) (p 1) + orderTerm (p 6) (p 4) + orderTerm (p 5) (p 4)) +
      (term (p 1) (p 4) (p 7) + term (p 1) (p 4) (p 3) + term (p 7) (p 3) (p 1) + term (p 7) (p 3) (p 4) + orderTerm (p 7) (p 1) + orderTerm (p 3) (p 1) + orderTerm (p 7) (p 4) + orderTerm (p 3) (p 4)) +
      (term (p 1) (p 4) (p 7) + term (p 1) (p 4) (p 5) + term (p 7) (p 5) (p 1) + term (p 7) (p 5) (p 4) + orderTerm (p 7) (p 1) + orderTerm (p 5) (p 1) + orderTerm (p 7) (p 4) + orderTerm (p 5) (p 4)) +
      (term (p 1) (p 5) (p 6) + term (p 1) (p 5) (p 3) + term (p 6) (p 3) (p 1) + term (p 6) (p 3) (p 5) + orderTerm (p 6) (p 1) + orderTerm (p 3) (p 1) + orderTerm (p 6) (p 5) + orderTerm (p 3) (p 5)) +
      (term (p 1) (p 5) (p 6) + term (p 1) (p 5) (p 2) + term (p 6) (p 2) (p 1) + term (p 6) (p 2) (p 5) + orderTerm (p 6) (p 1) + orderTerm (p 2) (p 1) + orderTerm (p 6) (p 5) + orderTerm (p 2) (p 5)) +
      (term (p 1) (p 5) (p 2) + term (p 1) (p 5) (p 4) + term (p 2) (p 4) (p 1) + term (p 2) (p 4) (p 5) + orderTerm (p 2) (p 1) + orderTerm (p 4) (p 1) + orderTerm (p 2) (p 5) + orderTerm (p 4) (p 5)) +
      (term (p 1) (p 5) (p 7) + term (p 1) (p 5) (p 3) + term (p 7) (p 3) (p 1) + term (p 7) (p 3) (p 5) + orderTerm (p 7) (p 1) + orderTerm (p 3) (p 1) + orderTerm (p 7) (p 5) + orderTerm (p 3) (p 5)) +
      (term (p 1) (p 5) (p 7) + term (p 1) (p 5) (p 4) + term (p 7) (p 4) (p 1) + term (p 7) (p 4) (p 5) + orderTerm (p 7) (p 1) + orderTerm (p 4) (p 1) + orderTerm (p 7) (p 5) + orderTerm (p 4) (p 5)) +
      (term (p 6) (p 3) (p 7) + term (p 6) (p 3) (p 4) + term (p 7) (p 4) (p 6) + term (p 7) (p 4) (p 3) + orderTerm (p 7) (p 6) + orderTerm (p 4) (p 6) + orderTerm (p 7) (p 3) + orderTerm (p 4) (p 3)) +
      (term (p 6) (p 3) (p 7) + term (p 6) (p 3) (p 5) + term (p 7) (p 5) (p 6) + term (p 7) (p 5) (p 3) + orderTerm (p 7) (p 6) + orderTerm (p 5) (p 6) + orderTerm (p 7) (p 3) + orderTerm (p 5) (p 3)) +
      (term (p 6) (p 2) (p 7) + term (p 6) (p 2) (p 3) + term (p 7) (p 3) (p 6) + term (p 7) (p 3) (p 2) + orderTerm (p 7) (p 6) + orderTerm (p 3) (p 6) + orderTerm (p 7) (p 2) + orderTerm (p 3) (p 2)) +
      (term (p 2) (p 4) (p 7) + term (p 2) (p 4) (p 3) + term (p 7) (p 3) (p 2) + term (p 7) (p 3) (p 4) + orderTerm (p 7) (p 2) + orderTerm (p 3) (p 2) + orderTerm (p 7) (p 4) + orderTerm (p 3) (p 4)) +
      (term (p 6) (p 2) (p 7) + term (p 6) (p 2) (p 5) + term (p 7) (p 5) (p 6) + term (p 7) (p 5) (p 2) + orderTerm (p 7) (p 6) + orderTerm (p 5) (p 6) + orderTerm (p 7) (p 2) + orderTerm (p 5) (p 2)) +
      (term (p 2) (p 4) (p 7) + term (p 2) (p 4) (p 5) + term (p 7) (p 5) (p 2) + term (p 7) (p 5) (p 4) + orderTerm (p 7) (p 2) + orderTerm (p 5) (p 2) + orderTerm (p 7) (p 4) + orderTerm (p 5) (p 4)) +
      (term (p 6) (p 5) (p 7) + term (p 6) (p 5) (p 3) + term (p 7) (p 3) (p 6) + term (p 7) (p 3) (p 5) + orderTerm (p 7) (p 6) + orderTerm (p 3) (p 6) + orderTerm (p 7) (p 5) + orderTerm (p 3) (p 5)) +
      (term (p 6) (p 5) (p 7) + term (p 6) (p 5) (p 4) + term (p 7) (p 4) (p 6) + term (p 7) (p 4) (p 5) + orderTerm (p 7) (p 6) + orderTerm (p 4) (p 6) + orderTerm (p 7) (p 5) + orderTerm (p 4) (p 5))=0 := by
    simp only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,add_zero]
  have grouped :
      (term (p 1) (p 8) (p 6) + term (p 1) (p 8) (p 2) + term (p 6) (p 2) (p 1) + term (p 6) (p 2) (p 8) + orderTerm (p 6) (p 1) + orderTerm (p 2) (p 1) + orderTerm (p 6) (p 8) + orderTerm (p 2) (p 8)) +
      (term (p 1) (p 8) (p 2) + term (p 1) (p 8) (p 4) + term (p 2) (p 4) (p 1) + term (p 2) (p 4) (p 8) + orderTerm (p 2) (p 1) + orderTerm (p 4) (p 1) + orderTerm (p 2) (p 8) + orderTerm (p 4) (p 8)) +
      (term (p 8) (p 0) (p 6) + term (p 8) (p 0) (p 2) + term (p 6) (p 2) (p 8) + term (p 6) (p 2) (p 0) + orderTerm (p 6) (p 8) + orderTerm (p 2) (p 8) + orderTerm (p 6) (p 0) + orderTerm (p 2) (p 0)) +
      (term (p 8) (p 0) (p 2) + term (p 8) (p 0) (p 4) + term (p 2) (p 4) (p 8) + term (p 2) (p 4) (p 0) + orderTerm (p 2) (p 8) + orderTerm (p 4) (p 8) + orderTerm (p 2) (p 0) + orderTerm (p 4) (p 0)) +
      (term (p 0) (p 3) (p 6) + term (p 0) (p 3) (p 2) + term (p 6) (p 2) (p 0) + term (p 6) (p 2) (p 3) + orderTerm (p 6) (p 0) + orderTerm (p 2) (p 0) + orderTerm (p 6) (p 3) + orderTerm (p 2) (p 3)) +
      (term (p 0) (p 3) (p 2) + term (p 0) (p 3) (p 4) + term (p 2) (p 4) (p 0) + term (p 2) (p 4) (p 3) + orderTerm (p 2) (p 0) + orderTerm (p 4) (p 0) + orderTerm (p 2) (p 3) + orderTerm (p 4) (p 3)) +
      (term (p 1) (p 8) (p 6) + term (p 1) (p 8) (p 5) + term (p 6) (p 5) (p 1) + term (p 6) (p 5) (p 8) + orderTerm (p 6) (p 1) + orderTerm (p 5) (p 1) + orderTerm (p 6) (p 8) + orderTerm (p 5) (p 8)) +
      (term (p 8) (p 0) (p 6) + term (p 8) (p 0) (p 5) + term (p 6) (p 5) (p 8) + term (p 6) (p 5) (p 0) + orderTerm (p 6) (p 8) + orderTerm (p 5) (p 8) + orderTerm (p 6) (p 0) + orderTerm (p 5) (p 0)) +
      (term (p 0) (p 3) (p 6) + term (p 0) (p 3) (p 5) + term (p 6) (p 5) (p 0) + term (p 6) (p 5) (p 3) + orderTerm (p 6) (p 0) + orderTerm (p 5) (p 0) + orderTerm (p 6) (p 3) + orderTerm (p 5) (p 3)) +
      (term (p 1) (p 8) (p 7) + term (p 1) (p 8) (p 4) + term (p 7) (p 4) (p 1) + term (p 7) (p 4) (p 8) + orderTerm (p 7) (p 1) + orderTerm (p 4) (p 1) + orderTerm (p 7) (p 8) + orderTerm (p 4) (p 8)) +
      (term (p 8) (p 0) (p 7) + term (p 8) (p 0) (p 4) + term (p 7) (p 4) (p 8) + term (p 7) (p 4) (p 0) + orderTerm (p 7) (p 8) + orderTerm (p 4) (p 8) + orderTerm (p 7) (p 0) + orderTerm (p 4) (p 0)) +
      (term (p 0) (p 3) (p 7) + term (p 0) (p 3) (p 4) + term (p 7) (p 4) (p 0) + term (p 7) (p 4) (p 3) + orderTerm (p 7) (p 0) + orderTerm (p 4) (p 0) + orderTerm (p 7) (p 3) + orderTerm (p 4) (p 3)) +
      (term (p 1) (p 8) (p 7) + term (p 1) (p 8) (p 5) + term (p 7) (p 5) (p 1) + term (p 7) (p 5) (p 8) + orderTerm (p 7) (p 1) + orderTerm (p 5) (p 1) + orderTerm (p 7) (p 8) + orderTerm (p 5) (p 8)) +
      (term (p 8) (p 0) (p 7) + term (p 8) (p 0) (p 5) + term (p 7) (p 5) (p 8) + term (p 7) (p 5) (p 0) + orderTerm (p 7) (p 8) + orderTerm (p 5) (p 8) + orderTerm (p 7) (p 0) + orderTerm (p 5) (p 0)) +
      (term (p 0) (p 3) (p 7) + term (p 0) (p 3) (p 5) + term (p 7) (p 5) (p 0) + term (p 7) (p 5) (p 3) + orderTerm (p 7) (p 0) + orderTerm (p 5) (p 0) + orderTerm (p 7) (p 3) + orderTerm (p 5) (p 3)) +
      (term (p 1) (p 4) (p 6) + term (p 1) (p 4) (p 3) + term (p 6) (p 3) (p 1) + term (p 6) (p 3) (p 4) + orderTerm (p 6) (p 1) + orderTerm (p 3) (p 1) + orderTerm (p 6) (p 4) + orderTerm (p 3) (p 4)) +
      (term (p 1) (p 4) (p 6) + term (p 1) (p 4) (p 5) + term (p 6) (p 5) (p 1) + term (p 6) (p 5) (p 4) + orderTerm (p 6) (p 1) + orderTerm (p 5) (p 1) + orderTerm (p 6) (p 4) + orderTerm (p 5) (p 4)) +
      (term (p 1) (p 4) (p 7) + term (p 1) (p 4) (p 3) + term (p 7) (p 3) (p 1) + term (p 7) (p 3) (p 4) + orderTerm (p 7) (p 1) + orderTerm (p 3) (p 1) + orderTerm (p 7) (p 4) + orderTerm (p 3) (p 4)) +
      (term (p 1) (p 4) (p 7) + term (p 1) (p 4) (p 5) + term (p 7) (p 5) (p 1) + term (p 7) (p 5) (p 4) + orderTerm (p 7) (p 1) + orderTerm (p 5) (p 1) + orderTerm (p 7) (p 4) + orderTerm (p 5) (p 4)) +
      (term (p 1) (p 5) (p 6) + term (p 1) (p 5) (p 3) + term (p 6) (p 3) (p 1) + term (p 6) (p 3) (p 5) + orderTerm (p 6) (p 1) + orderTerm (p 3) (p 1) + orderTerm (p 6) (p 5) + orderTerm (p 3) (p 5)) +
      (term (p 1) (p 5) (p 6) + term (p 1) (p 5) (p 2) + term (p 6) (p 2) (p 1) + term (p 6) (p 2) (p 5) + orderTerm (p 6) (p 1) + orderTerm (p 2) (p 1) + orderTerm (p 6) (p 5) + orderTerm (p 2) (p 5)) +
      (term (p 1) (p 5) (p 2) + term (p 1) (p 5) (p 4) + term (p 2) (p 4) (p 1) + term (p 2) (p 4) (p 5) + orderTerm (p 2) (p 1) + orderTerm (p 4) (p 1) + orderTerm (p 2) (p 5) + orderTerm (p 4) (p 5)) +
      (term (p 1) (p 5) (p 7) + term (p 1) (p 5) (p 3) + term (p 7) (p 3) (p 1) + term (p 7) (p 3) (p 5) + orderTerm (p 7) (p 1) + orderTerm (p 3) (p 1) + orderTerm (p 7) (p 5) + orderTerm (p 3) (p 5)) +
      (term (p 1) (p 5) (p 7) + term (p 1) (p 5) (p 4) + term (p 7) (p 4) (p 1) + term (p 7) (p 4) (p 5) + orderTerm (p 7) (p 1) + orderTerm (p 4) (p 1) + orderTerm (p 7) (p 5) + orderTerm (p 4) (p 5)) +
      (term (p 6) (p 3) (p 7) + term (p 6) (p 3) (p 4) + term (p 7) (p 4) (p 6) + term (p 7) (p 4) (p 3) + orderTerm (p 7) (p 6) + orderTerm (p 4) (p 6) + orderTerm (p 7) (p 3) + orderTerm (p 4) (p 3)) +
      (term (p 6) (p 3) (p 7) + term (p 6) (p 3) (p 5) + term (p 7) (p 5) (p 6) + term (p 7) (p 5) (p 3) + orderTerm (p 7) (p 6) + orderTerm (p 5) (p 6) + orderTerm (p 7) (p 3) + orderTerm (p 5) (p 3)) +
      (term (p 6) (p 2) (p 7) + term (p 6) (p 2) (p 3) + term (p 7) (p 3) (p 6) + term (p 7) (p 3) (p 2) + orderTerm (p 7) (p 6) + orderTerm (p 3) (p 6) + orderTerm (p 7) (p 2) + orderTerm (p 3) (p 2)) +
      (term (p 2) (p 4) (p 7) + term (p 2) (p 4) (p 3) + term (p 7) (p 3) (p 2) + term (p 7) (p 3) (p 4) + orderTerm (p 7) (p 2) + orderTerm (p 3) (p 2) + orderTerm (p 7) (p 4) + orderTerm (p 3) (p 4)) +
      (term (p 6) (p 2) (p 7) + term (p 6) (p 2) (p 5) + term (p 7) (p 5) (p 6) + term (p 7) (p 5) (p 2) + orderTerm (p 7) (p 6) + orderTerm (p 5) (p 6) + orderTerm (p 7) (p 2) + orderTerm (p 5) (p 2)) +
      (term (p 2) (p 4) (p 7) + term (p 2) (p 4) (p 5) + term (p 7) (p 5) (p 2) + term (p 7) (p 5) (p 4) + orderTerm (p 7) (p 2) + orderTerm (p 5) (p 2) + orderTerm (p 7) (p 4) + orderTerm (p 5) (p 4)) +
      (term (p 6) (p 5) (p 7) + term (p 6) (p 5) (p 3) + term (p 7) (p 3) (p 6) + term (p 7) (p 3) (p 5) + orderTerm (p 7) (p 6) + orderTerm (p 3) (p 6) + orderTerm (p 7) (p 5) + orderTerm (p 3) (p 5)) +
      (term (p 6) (p 5) (p 7) + term (p 6) (p 5) (p 4) + term (p 7) (p 4) (p 6) + term (p 7) (p 4) (p 5) + orderTerm (p 7) (p 6) + orderTerm (p 4) (p 6) + orderTerm (p 7) (p 5) + orderTerm (p 4) (p 5))=
      (term (p 0) (p 3) (p 2) + term (p 0) (p 3) (p 2)) +
      (term (p 0) (p 3) (p 4) + term (p 0) (p 3) (p 4)) +
      (term (p 0) (p 3) (p 5) + term (p 0) (p 3) (p 5)) +
      (term (p 0) (p 3) (p 6) + term (p 0) (p 3) (p 6)) +
      (term (p 0) (p 3) (p 7) + term (p 0) (p 3) (p 7)) +
      (term (p 1) (p 4) (p 3) + term (p 1) (p 4) (p 3)) +
      (term (p 1) (p 4) (p 5) + term (p 1) (p 4) (p 5)) +
      (term (p 1) (p 4) (p 6) + term (p 1) (p 4) (p 6)) +
      (term (p 1) (p 4) (p 7) + term (p 1) (p 4) (p 7)) +
      (term (p 1) (p 5) (p 2) + term (p 1) (p 5) (p 2)) +
      (term (p 1) (p 5) (p 3) + term (p 1) (p 5) (p 3)) +
      (term (p 1) (p 5) (p 4) + term (p 1) (p 5) (p 4)) +
      (term (p 1) (p 5) (p 6) + term (p 1) (p 5) (p 6)) +
      (term (p 1) (p 5) (p 7) + term (p 1) (p 5) (p 7)) +
      (term (p 1) (p 8) (p 2) + term (p 1) (p 8) (p 2)) +
      (term (p 1) (p 8) (p 4) + term (p 1) (p 8) (p 4)) +
      (term (p 1) (p 8) (p 5) + term (p 1) (p 8) (p 5)) +
      (term (p 1) (p 8) (p 6) + term (p 1) (p 8) (p 6)) +
      (term (p 1) (p 8) (p 7) + term (p 1) (p 8) (p 7)) +
      (term (p 2) (p 4) (p 0) + term (p 2) (p 4) (p 0)) +
      (term (p 2) (p 4) (p 1) + term (p 2) (p 4) (p 1)) +
      (term (p 2) (p 4) (p 3) + term (p 2) (p 4) (p 3)) +
      (term (p 2) (p 4) (p 5) + term (p 2) (p 4) (p 5)) +
      (term (p 2) (p 4) (p 7) + term (p 2) (p 4) (p 7)) +
      (term (p 2) (p 4) (p 8) + term (p 2) (p 4) (p 8)) +
      (term (p 6) (p 2) (p 0) + term (p 6) (p 2) (p 0)) +
      (term (p 6) (p 2) (p 1) + term (p 6) (p 2) (p 1)) +
      (term (p 6) (p 2) (p 3) + term (p 6) (p 2) (p 3)) +
      (term (p 6) (p 2) (p 5) + term (p 6) (p 2) (p 5)) +
      (term (p 6) (p 2) (p 7) + term (p 6) (p 2) (p 7)) +
      (term (p 6) (p 2) (p 8) + term (p 6) (p 2) (p 8)) +
      (term (p 6) (p 3) (p 1) + term (p 6) (p 3) (p 1)) +
      (term (p 6) (p 3) (p 4) + term (p 6) (p 3) (p 4)) +
      (term (p 6) (p 3) (p 5) + term (p 6) (p 3) (p 5)) +
      (term (p 6) (p 3) (p 7) + term (p 6) (p 3) (p 7)) +
      (term (p 6) (p 5) (p 0) + term (p 6) (p 5) (p 0)) +
      (term (p 6) (p 5) (p 1) + term (p 6) (p 5) (p 1)) +
      (term (p 6) (p 5) (p 3) + term (p 6) (p 5) (p 3)) +
      (term (p 6) (p 5) (p 4) + term (p 6) (p 5) (p 4)) +
      (term (p 6) (p 5) (p 7) + term (p 6) (p 5) (p 7)) +
      (term (p 6) (p 5) (p 8) + term (p 6) (p 5) (p 8)) +
      (term (p 7) (p 3) (p 1) + term (p 7) (p 3) (p 1)) +
      (term (p 7) (p 3) (p 2) + term (p 7) (p 3) (p 2)) +
      (term (p 7) (p 3) (p 4) + term (p 7) (p 3) (p 4)) +
      (term (p 7) (p 3) (p 5) + term (p 7) (p 3) (p 5)) +
      (term (p 7) (p 3) (p 6) + term (p 7) (p 3) (p 6)) +
      (term (p 7) (p 4) (p 0) + term (p 7) (p 4) (p 0)) +
      (term (p 7) (p 4) (p 1) + term (p 7) (p 4) (p 1)) +
      (term (p 7) (p 4) (p 3) + term (p 7) (p 4) (p 3)) +
      (term (p 7) (p 4) (p 5) + term (p 7) (p 4) (p 5)) +
      (term (p 7) (p 4) (p 6) + term (p 7) (p 4) (p 6)) +
      (term (p 7) (p 4) (p 8) + term (p 7) (p 4) (p 8)) +
      (term (p 7) (p 5) (p 0) + term (p 7) (p 5) (p 0)) +
      (term (p 7) (p 5) (p 1) + term (p 7) (p 5) (p 1)) +
      (term (p 7) (p 5) (p 2) + term (p 7) (p 5) (p 2)) +
      (term (p 7) (p 5) (p 3) + term (p 7) (p 5) (p 3)) +
      (term (p 7) (p 5) (p 4) + term (p 7) (p 5) (p 4)) +
      (term (p 7) (p 5) (p 6) + term (p 7) (p 5) (p 6)) +
      (term (p 7) (p 5) (p 8) + term (p 7) (p 5) (p 8)) +
      (term (p 8) (p 0) (p 2) + term (p 8) (p 0) (p 2)) +
      (term (p 8) (p 0) (p 4) + term (p 8) (p 0) (p 4)) +
      (term (p 8) (p 0) (p 5) + term (p 8) (p 0) (p 5)) +
      (term (p 8) (p 0) (p 6) + term (p 8) (p 0) (p 6)) +
      (term (p 8) (p 0) (p 7) + term (p 8) (p 0) (p 7)) +
      (orderTerm (p 2) (p 0) + orderTerm (p 2) (p 0)) +
      (orderTerm (p 2) (p 0) + orderTerm (p 2) (p 0)) +
      (orderTerm (p 2) (p 1) + orderTerm (p 2) (p 1)) +
      (orderTerm (p 2) (p 1) + orderTerm (p 2) (p 1)) +
      (orderTerm (p 2) (p 3) + orderTerm (p 2) (p 3)) +
      (orderTerm (p 2) (p 5) + orderTerm (p 2) (p 5)) +
      (orderTerm (p 2) (p 8) + orderTerm (p 2) (p 8)) +
      (orderTerm (p 2) (p 8) + orderTerm (p 2) (p 8)) +
      (orderTerm (p 3) (p 1) + orderTerm (p 3) (p 1)) +
      (orderTerm (p 3) (p 1) + orderTerm (p 3) (p 1)) +
      (orderTerm (p 3) (p 2) + orderTerm (p 3) (p 2)) +
      (orderTerm (p 3) (p 4) + orderTerm (p 3) (p 4)) +
      (orderTerm (p 3) (p 5) + orderTerm (p 3) (p 5)) +
      (orderTerm (p 3) (p 6) + orderTerm (p 3) (p 6)) +
      (orderTerm (p 4) (p 0) + orderTerm (p 4) (p 0)) +
      (orderTerm (p 4) (p 0) + orderTerm (p 4) (p 0)) +
      (orderTerm (p 4) (p 1) + orderTerm (p 4) (p 1)) +
      (orderTerm (p 4) (p 1) + orderTerm (p 4) (p 1)) +
      (orderTerm (p 4) (p 3) + orderTerm (p 4) (p 3)) +
      (orderTerm (p 4) (p 5) + orderTerm (p 4) (p 5)) +
      (orderTerm (p 4) (p 6) + orderTerm (p 4) (p 6)) +
      (orderTerm (p 4) (p 8) + orderTerm (p 4) (p 8)) +
      (orderTerm (p 4) (p 8) + orderTerm (p 4) (p 8)) +
      (orderTerm (p 5) (p 0) + orderTerm (p 5) (p 0)) +
      (orderTerm (p 5) (p 0) + orderTerm (p 5) (p 0)) +
      (orderTerm (p 5) (p 1) + orderTerm (p 5) (p 1)) +
      (orderTerm (p 5) (p 1) + orderTerm (p 5) (p 1)) +
      (orderTerm (p 5) (p 2) + orderTerm (p 5) (p 2)) +
      (orderTerm (p 5) (p 3) + orderTerm (p 5) (p 3)) +
      (orderTerm (p 5) (p 4) + orderTerm (p 5) (p 4)) +
      (orderTerm (p 5) (p 6) + orderTerm (p 5) (p 6)) +
      (orderTerm (p 5) (p 8) + orderTerm (p 5) (p 8)) +
      (orderTerm (p 5) (p 8) + orderTerm (p 5) (p 8)) +
      (orderTerm (p 6) (p 0) + orderTerm (p 6) (p 0)) +
      (orderTerm (p 6) (p 0) + orderTerm (p 6) (p 0)) +
      (orderTerm (p 6) (p 1) + orderTerm (p 6) (p 1)) +
      (orderTerm (p 6) (p 1) + orderTerm (p 6) (p 1)) +
      (orderTerm (p 6) (p 1) + orderTerm (p 6) (p 1)) +
      (orderTerm (p 6) (p 3) + orderTerm (p 6) (p 3)) +
      (orderTerm (p 6) (p 4) + orderTerm (p 6) (p 4)) +
      (orderTerm (p 6) (p 5) + orderTerm (p 6) (p 5)) +
      (orderTerm (p 6) (p 8) + orderTerm (p 6) (p 8)) +
      (orderTerm (p 6) (p 8) + orderTerm (p 6) (p 8)) +
      (orderTerm (p 7) (p 0) + orderTerm (p 7) (p 0)) +
      (orderTerm (p 7) (p 0) + orderTerm (p 7) (p 0)) +
      (orderTerm (p 7) (p 1) + orderTerm (p 7) (p 1)) +
      (orderTerm (p 7) (p 1) + orderTerm (p 7) (p 1)) +
      (orderTerm (p 7) (p 1) + orderTerm (p 7) (p 1)) +
      (orderTerm (p 7) (p 2) + orderTerm (p 7) (p 2)) +
      (orderTerm (p 7) (p 2) + orderTerm (p 7) (p 2)) +
      (orderTerm (p 7) (p 3) + orderTerm (p 7) (p 3)) +
      (orderTerm (p 7) (p 3) + orderTerm (p 7) (p 3)) +
      (orderTerm (p 7) (p 4) + orderTerm (p 7) (p 4)) +
      (orderTerm (p 7) (p 4) + orderTerm (p 7) (p 4)) +
      (orderTerm (p 7) (p 5) + orderTerm (p 7) (p 5)) +
      (orderTerm (p 7) (p 5) + orderTerm (p 7) (p 5)) +
      (orderTerm (p 7) (p 6) + orderTerm (p 7) (p 6)) +
      (orderTerm (p 7) (p 6) + orderTerm (p 7) (p 6)) +
      (orderTerm (p 7) (p 6) + orderTerm (p 7) (p 6)) +
      (orderTerm (p 7) (p 8) + orderTerm (p 7) (p 8)) +
      (orderTerm (p 7) (p 8) + orderTerm (p 7) (p 8)) +
      (orderTerm (p 3) (p 4) + orderTerm (p 4) (p 3)) +
      (orderTerm (p 3) (p 5) + orderTerm (p 5) (p 3)) +
      (orderTerm (p 4) (p 5) + orderTerm (p 5) (p 4)) := by
    ac_rfl
  have twice : (2:F)=0 := by decide
  have dup (x : F) : x+x=0 := by rw [←two_mul,twice,zero_mul]
  rw [grouped] at allPairs
  simp only [dup,zero_add,add_zero,r0,r1,r2] at allPairs
  exact (by decide : (1:F)+1+1≠0) allPairs
#print axioms no_model_3

theorem only_cube (c : Fin 4) (h : HasIndependentEdgeDrawing (model c)) : c=1 := by
  fin_cases c
  · exact (no_model_0 h).elim
  · rfl
  · exact (no_model_2 h).elim
  · exact (no_model_3 h).elim

theorem drawing_of_embedding {X Y : Type*} {A : SimpleGraph X} {B : SimpleGraph Y}
    (h : HasIndependentEdgeDrawing B) (emb : A ↪g B) : HasIndependentEdgeDrawing A := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p ∘ emb,?_⟩
  intro a b c d ab cd ac ad bc bd
  exact hp _ _ _ _ (emb.map_rel_iff.mpr ab) (emb.map_rel_iff.mpr cd)
    (fun h=>ac (emb.injective h)) (fun h=>ad (emb.injective h))
    (fun h=>bc (emb.injective h)) (fun h=>bd (emb.injective h))

#print axioms only_cube
end CubicAttachment.NinePort
