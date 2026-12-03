import DegreeColoringThresholds
import MatchingRegularEdgeCover
import ClawFreeCoverSharp
import EulerianTriameterSharp

namespace MaximumMatchingAugment.OrderDegreeRows
open SimpleGraph MatchingTotal Finset
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem row5259 (h : 3*Fintype.card V<2*G.edgeFinset.card) : ¬∀ v,G.degree v≤3 := by
  intro small
  have H : ∑ v,G.degree v≤∑ _v : V,(3:ℕ) := sum_le_sum fun v _=>small v
  rw [G.sum_degrees_eq_twice_card_edges] at H
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at H
  omega

theorem row5258 (h : 3*Fintype.card V<2*G.edgeFinset.card) : ¬G.IsRegularOfDegree 3 :=
  fun cubic=>row5259 G h (fun v=>(cubic v).le)

theorem row5260 {q : ℕ} (cq : G.chromaticNumber=(q:ℕ∞))
    (h : Fintype.card V+4<3*q) : ¬G.IsBipartite := by
  intro b
  have col : G.Colorable 2 := b
  have bound : q≤2 := by exact_mod_cast (cq ▸ col.chromaticNumber_le)
  have size := G.colorable_of_fintype.chromaticNumber_le
  rw [cq] at size
  have size' : q≤Fintype.card V := by exact_mod_cast size
  omega

private theorem covers_no_iso {F : Family V} (cover : IsEdgeCover G F) :
    ∀ x,∃ y,G.Adj x y := by
  intro x
  have xu : x∈used F := cover.2 ▸ mem_univ x
  obtain ⟨p,hp,xp⟩ := mem_used.mp xu
  obtain ⟨a,b,e,rfl⟩ := (edge_iff' G _).mp (cover.1 hp)
  rcases (show x=a ∨ x=b by simpa using xp) with rfl|rfl
  · exact ⟨b,e⟩
  · exact ⟨a,e.symm⟩

private theorem cover_order_bound {M F : Family V} (m : IsMaximum G M)
    (cover : IsEdgeCover G F) (minF : ∀ F',IsEdgeCover G F' → F.card≤F'.card)
    (short : (univ\used M).card≤M.card) : 3*F.card≤2*Fintype.card V := by
  obtain ⟨E,e,cap⟩ := edge_cover_from_maximum G m (covers_no_iso G cover)
  have eMin := minF E e
  have h := card_sdiff_add_card_eq_card (subset_univ (used M))
  rw [used_card_eq G m,card_univ] at h
  omega

theorem row5264 {F : Family V} (cover : IsEdgeCover G F)
    (minF : ∀ F',IsEdgeCover G F' → F.card≤F'.card)
    (h : 2*Fintype.card V<3*F.card) : ¬ClawFreeTree.ClawFree G := by
  intro claw
  obtain ⟨M,m⟩ := exists_maximum G
  exact (not_lt_of_ge (cover_order_bound G m cover minF
    (unmatched_le_matching_claw G m claw (covers_no_iso G cover)))) h

theorem row5265 {F : Family V} (cover : IsEdgeCover G F)
    (minF : ∀ F',IsEdgeCover G F' → F.card≤F'.card)
    (h : 2*Fintype.card V<3*F.card) : ¬∃ d,G.IsRegularOfDegree d := by
  rintro ⟨d,r⟩
  obtain ⟨M,m⟩ := exists_maximum G
  exact (not_lt_of_ge (cover_order_bound G m cover minF
    (unmatched_le_matching_regular G m r (covers_no_iso G cover)))) h

theorem row5275 (h : Fintype.card V<G.edgeFinset.card+1) : ¬G.IsTree :=
  fun t=>(not_lt_of_ge t.card_edgeFinset.le) h

open EulerianDiameter in
theorem row5277_counterexamples (t : ℕ) (large : 4≤t) :
    (SquareChain.graph t).Connected ∧ (∀ v,Even ((SquareChain.graph t).degree v)) ∧
      Fintype.card (SquareChain.V t)+2<triameter (SquareChain.graph t) := by
  refine ⟨SquareChain.connected t,SquareChain.even_degree t,?_⟩
  rw [SquareChain.order,SquareChain.triameter_exact _ (by omega)]
  omega

#print axioms row5258
#print axioms row5259
#print axioms row5260
#print axioms row5264
#print axioms row5265
#print axioms row5275
#print axioms row5277_counterexamples
end MaximumMatchingAugment.OrderDegreeRows
