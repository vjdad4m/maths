import CubicOddDeficiencyGeneral
import CubicSharpUniversal
import MatchingCubicParity
import MaximumMatchingAugment

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem cubic_general_matching_bound {M : Family V} (m : IsMaximum G M)
    (degree : G.IsRegularOfDegree 3) (conn : G.Connected) :
    Fintype.card V≤2*M.card+2*((Fintype.card V+2)/18) := by
  let k := 2*((Fintype.card V+2)/18)
  have he := cubic_order_even G degree
  have E : Even (Fintype.card V) := ⟨Fintype.card V/2,by omega⟩
  have K : Even k := ⟨(Fintype.card V+2)/18,by dsimp [k]; omega⟩
  have hdef (S : Set V) : (TuttePadding.D G S).coe.oddComponents.ncard≤S.ncard+k := by
    have d := CubicOddDeficiency.deficiency_cubic G degree conn S
    change 9*(TuttePadding.D G S).coe.oddComponents.ncard ≤ Fintype.card V+9*S.ncard+2 at d
    have count := TuttePadding.left_cut_card G S
    have par := odd_ncard_oddComponents ((TuttePadding.D G S).coe)
    by_cases h : Odd (TuttePadding.D G S).coe.oddComponents.ncard
    · obtain ⟨a,ha⟩ := h
      obtain ⟨b,hb⟩ := par.mp ⟨a,ha⟩
      dsimp [k]
      omega
    · have hEV := Nat.not_odd_iff_even.mp h
      have hN := Nat.not_odd_iff_even.mp (fun e=>h (par.mpr e))
      obtain ⟨a,ha⟩ := hEV
      obtain ⟨b,hb⟩ := hN
      dsimp [k]
      omega
  obtain ⟨P,hP⟩ := TuttePadding.perfect_extension_of G E K hdef
  obtain ⟨N,hs,hm,hc⟩ := CubicSharpUniversal.matching_from_pad G hP
  exact hc.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (m.2.2 N hs hm)) k)

theorem row5068_connected {M : Family V} (m : IsMaximum G M)
    (r : ℕ) (degree : G.IsRegularOfDegree 3) (conn : G.Connected)
    (replay : CubicResidue.Replay ((univ : Finset V).val.map (fun v=>G.degree v)) r) :
    3*r≤2*M.card := by
  have b := cubic_general_matching_bound G m degree conn
  have even := cubic_order_even G degree
  obtain ⟨v⟩ := conn.nonempty
  have nv := G.degree_lt_card_verts v
  rw [degree v] at nv
  have res := CubicResidue.exact_cubic_order G degree replay
  omega

#print axioms cubic_general_matching_bound
#print axioms row5068_connected
end MaximumMatchingAugment
