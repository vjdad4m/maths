import SteinerCliquePorts
import TriangleFreeTriameter
import MatchingOneCenter

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem triple_distance_four_matching_of_four_clique
    (conn : G.Connected) {M : Family V} (m : IsMaximum G M) {S : Finset V}
    (cl : G.IsClique (S:Set V)) (sz : S.card=4) (x y z : V) :
    G.dist x y+G.dist x z+G.dist y z+2≤4*M.card := by
  classical
  obtain ⟨D,minimum⟩ := minimal_steiner_arms_exists conn x y z
  by_cases q : (D.cliqueMeet S).card≤2
  · have sub : D.cliqueMeet S⊆S := fun v h=>((D.mem_cliqueMeet S v).mp h).1
    have dsize := card_sdiff_add_card_eq_card sub
    rw [sz] at dsize
    obtain ⟨p,hp,r,hr,ne⟩ := one_lt_card.mp (show 1 < (S\D.cliqueMeet S).card by omega)
    have ps := (mem_sdiff.mp hp).1
    have rs := (mem_sdiff.mp hr).1
    have pn := fun a=>(mem_sdiff.mp hp).2 ((D.mem_cliqueMeet S p).mpr ⟨ps,a⟩)
    have rn := fun a=>(mem_sdiff.mp hr).2 ((D.mem_cliqueMeet S r).mpr ⟨rs,a⟩)
    have h := tips_distance_four_matching_of_external_edge G m
      D.A D.B D.C D.ab D.ac D.bc (cl ps rs ne) pn rn
    simpa only [D.x_eq,D.y_eq,D.z_eq] using h
  · have h := D.minimum_clique_ports_bound minimum cl sz (by omega) m
    omega

theorem triameter_four_matching_of_four_clique
    (conn : G.Connected) {M : Family V} (m : IsMaximum G M) {S : Finset V}
    (cl : G.IsClique (S:Set V)) (sz : S.card=4) :
    TriangleFreeTriameter.triameter G+2≤4*M.card := by
  have p := triple_distance_four_matching_of_four_clique G conn m cl sz
  have bound : TriangleFreeTriameter.triameter G≤4*M.card-2 := by
    simp only [TriangleFreeTriameter.triameter,Finset.sup_le_iff]
    intro a _ b _ c _
    have h := p a b c
    omega
  have h := p (conn.nonempty.some) (conn.nonempty.some) (conn.nonempty.some)
  omega

theorem row5103_5104 (conn : G.Connected) {M : Family V} (m : IsMaximum G M)
    (h : 4*M.card≤TriangleFreeTriameter.triameter G) : G.CliqueFree 4 := by
  intro S s
  have gap := triameter_four_matching_of_four_clique G conn m s.isClique s.card_eq
  omega

#print axioms row5103_5104
#print axioms triameter_four_matching_of_four_clique
end MaximumMatchingAugment
