import SharpCubicCover
import CubicSharpUniversal
import ClawFreeCoverSharp

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal

theorem sharp_cubic_matching_upper (k : ℕ) {M : Family (SharpCubicCover.V k)}
    (m : IsMaximum (SharpCubicCover.G k) M) : M.card≤11*(k+1) := by
  let G := SharpCubicCover.G k
  have iso (v) : ∃ w,G.Adj v w :=
    (G.degree_pos_iff_exists_adj v).mp (by rw [show G.degree v=3 from SharpCubicCover.cubic k v]; decide)
  obtain ⟨F,cov,hi⟩ := edge_cover_from_maximum G m iso
  have H : SharpCubicCover.EdgeCover F := by
    refine ⟨cov.1,fun v=>mem_used.mp ?_⟩
    rw [cov.2]
    exact mem_univ _
  have low := SharpCubicCover.cover_lower H
  have U := card_sdiff_add_card_eq_card (subset_univ (used M))
  rw [card_univ,used_card_eq G m,SharpCubicCover.order_exact] at U
  omega

theorem sharp_cubic_matching_exact (k : ℕ) {M : Family (SharpCubicCover.V k)}
    (m : IsMaximum (SharpCubicCover.G k) M) : M.card=11*(k+1) := by
  have exactData := SharpCubicCover.exact_family k
  obtain ⟨N,hs,hm,hl⟩ := CubicSharpUniversal.matching_bound (SharpCubicCover.G k)
    (SharpCubicCover.cubic k) (SharpCubicCover.connected k)
    (fun x y z xy xz yz=>exactData.2.2.2.1 x y z xy yz xz.symm)
  rw [SharpCubicCover.order_exact] at hl
  have le := m.2.2 N hs hm
  have hi := sharp_cubic_matching_upper k m
  omega

/-- An infinite family of connected triangle-free cubic counterexamples. -/
theorem row5063_counterexample (k : ℕ) (hk : 1≤k) :
    let G := SharpCubicCover.G k
    ∃ M : Family (SharpCubicCover.V k), IsMaximum G M ∧ G.Connected ∧
      G.IsRegularOfDegree 3 ∧
      CubicResidue.Replay ((univ : Finset (SharpCubicCover.V k)).val.map (fun v=>G.degree v)) (6*(k+1)) ∧
      M.card + 1 < 2*(6*(k+1)) := by
  obtain ⟨M,m⟩ := exists_maximum (SharpCubicCover.G k)
  have bound := sharp_cubic_matching_upper k m
  exact ⟨M,m,SharpCubicCover.connected k,SharpCubicCover.cubic k,
    (SharpCubicCover.exact_family k).2.2.2.2.2.2,by omega⟩

#print axioms sharp_cubic_matching_exact
#print axioms row5063_counterexample
end MaximumMatchingAugment
