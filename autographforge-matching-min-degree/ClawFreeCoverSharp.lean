import ClawFreeNearPerfect

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem used_card_eq {M : Family V} (m : IsMaximum G M) : (used M).card = 2*M.card := by
  classical
  unfold used
  change (M.biUnion (fun p=>p)).card = 2*M.card
  rw [card_biUnion (fun p hp q hq h=>m.2.1 p hp q hq h)]
  calc
    _ = ∑ _e∈M,2 := sum_congr rfl fun e he=>by
      obtain ⟨a,b,ab,rfl⟩ := (edge_iff' G _).mp (m.1 he)
      exact card_pair ab.ne
    _ = _ := by simp [Nat.mul_comm]

theorem edge_cover_bound_connected_claw_free {M F : Family V}
    (m : IsMaximum G M) (f : IsEdgeCover G F) (minF : ∀ E, IsEdgeCover G E → F.card≤E.card)
    (conn : G.Connected) (claw : ClawFreeTree.ClawFree G) : F.card≤M.card+1 := by
  classical
  have no_iso (x : V) : ∃ y,G.Adj x y := by
    have u : x∈used F := f.2 ▸ mem_univ x
    obtain ⟨p,hp,xp⟩ := mem_used.mp u
    obtain ⟨a,b,e,rfl⟩ := (edge_iff' G _).mp (f.1 hp)
    rcases (show x=a ∨ x=b by simpa using xp) with rfl|rfl
    · exact ⟨b,e⟩
    · exact ⟨a,e.symm⟩
  have h := ClawFreePathPeel.matching_half_of_connected_claw_free G m conn claw
  have cs := card_sdiff_add_card_eq_card (subset_univ (used M))
  rw [used_card_eq G m,card_univ] at cs
  obtain ⟨E,cov,size⟩ := edge_cover_from_maximum G m no_iso
  have fsize := minF E cov
  omega

theorem row5053_connected {M F : Family V} (m : IsMaximum G M)
    (f : IsEdgeCover G F) (minF : ∀ E, IsEdgeCover G E → F.card≤E.card)
    (conn : G.Connected) (bad : 7*M.card+5<4*F.card) :
    ¬ClawFreeTree.ClawFree G := by
  intro claw
  have bound := edge_cover_bound_connected_claw_free G m f minF conn claw
  omega

#print axioms row5053_connected
end MaximumMatchingAugment
