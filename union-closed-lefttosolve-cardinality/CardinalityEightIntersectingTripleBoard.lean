import CardinalityPairedCliqueSearch
import CardinalityEightOneSevenBoard

namespace UnionClosedBoundary.EightTripleIntersection
open Finset EightOneSeven

def edge (a b : ℕ) : Bool := a &&& b != 0

def thirdMasks : List ℕ :=
  (List.range 256).filter fun c =>
    width c == 3 && !(c.testBit 0) && edge 7 c && edge 25 c

def intersectBoard (c : ℕ) : List ℕ :=
  (List.range 256).filter fun a =>
    width a == 3 && edge 7 a && edge 25 a && edge c a

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem check : ∀ c ∈ thirdMasks, searchPairedClique edge 256 17 (intersectBoard c) = false := by
  decide +kernel

/-- On eight points, a family of at least seventeen intersecting triples
containing the two canonical triples cannot omit their common point. -/
theorem no_missing_root (T : Finset ℕ) (hT : 17 ≤ T.card)
    (hW : ∀ a ∈ T, a < 256 ∧ width a = 3)
    (ha : (7 : ℕ) ∈ T) (hb : (25 : ℕ) ∈ T)
    (hEdge : ∀ a ∈ T, ∀ b ∈ T, edge a b = true) :
    ∀ c ∈ T, c.testBit 0 = true := by
  intro c hc
  cases e : c.testBit 0
  · exfalso
    have hC : c ∈ thirdMasks := List.mem_filter.mpr
      ⟨List.mem_range.mpr (hW c hc).1,by simp [(hW c hc).2,e,hEdge 7 ha c hc,hEdge 25 hb c hc]⟩
    have hlen : (intersectBoard c).length ≤ 256 :=
      (List.length_filter_le ..).trans_eq List.length_range
    have h := searchPairedClique_complete edge 256 17 (intersectBoard c) hlen T
      (fun a hA => List.mem_filter.mpr
        ⟨List.mem_range.mpr (hW a hA).1,by simp [(hW a hA).2,hEdge 7 ha a hA,hEdge 25 hb a hA,
          hEdge c hc a hA]⟩) hT (fun a ha b hb _ => hEdge a ha b hb)
    rw [check c hC] at h
    contradiction
  · rfl

#print axioms no_missing_root
end UnionClosedBoundary.EightTripleIntersection
