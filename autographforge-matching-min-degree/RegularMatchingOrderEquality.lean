import RegularMatchingEquality

namespace MaximumMatchingAugment.RegularMatchingOrderEquality
open Finset SimpleGraph MatchingTotal RegularMatchingEquality

theorem row5286 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : Family V}
    (m : MaxMatching (edges G) M) (eq : Fintype.card V=4*M.card) :
    ¬∃ d,G.IsRegularOfDegree d := by
  have n : 0<Fintype.card V := Fintype.card_pos
  have pos : 0<M.card := by omega
  rintro ⟨d,r⟩
  have dpos : 0<d := by
    obtain ⟨P,hm⟩ := card_pos.mp pos
    obtain ⟨a,b,ab,_⟩ := (edge_iff' G P).mp (m.1 hm)
    rw [←r a]
    exact (G.degree_pos_iff_exists_adj a).mpr ⟨b,ab⟩
  have H := exact_edge_defect G m dpos r
  rw [eq] at H
  have D : 2*(2*d-1)*M.card+2*M.card=4*M.card*d := by
    calc
      _ = 2*((2*d-1+1)*M.card) := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤2*d)]; ring
  omega

#print axioms row5286
end MaximumMatchingAugment.RegularMatchingOrderEquality
