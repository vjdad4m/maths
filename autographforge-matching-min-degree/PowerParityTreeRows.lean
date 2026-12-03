import SubcubicPowerTwoForcing
import PowerPositiveConsequences
import TriameterComponents

namespace PowerParityTreeRows
open SimpleGraph Finset
open AutoGraphPowerBurning (power)
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem two_forcing_not_one (cub : G.IsRegularOfDegree 3) :
    CographPSD.forcingNumber G 2 ≠ 1 := by
  intro one
  have ex : {n | ∃ W : Finset V,W.card=n ∧ CographPSD.Forces G 2 W}.Nonempty :=
    ⟨_,univ,rfl,fun _ sub _=>eq_univ_of_forall (fun v=>sub (mem_univ v))⟩
  have h := Nat.sInf_mem ex
  change ∃ W, W.card = CographPSD.forcingNumber G 2 ∧ CographPSD.Forces G 2 W at h
  obtain ⟨W,sz,h⟩ := h
  rw [one] at sz
  obtain ⟨p,rfl⟩ := card_eq_one.mp sz
  have stable : CographPSD.Stable G 2 ({p}:Finset V) := by
    intro u up small
    obtain rfl := mem_singleton.mp up
    have e : G.neighborFinset u \ {u} = G.neighborFinset u := by
      apply sdiff_eq_left.mpr
      exact disjoint_singleton_right.mpr (by simp)
    rw [e,G.card_neighborFinset_eq_degree,cub u] at small
    omega
  have full := h {p} Subset.rfl stable
  obtain ⟨v,e⟩ := (G.degree_pos_iff_exists_adj p).mp (by rw [cub p]; decide)
  exact e.ne (mem_singleton.mp (full.symm ▸ mem_univ v)).symm

theorem row5502 [Nonempty V] (h : 7*power G = CographPSD.forcingNumber G 2+6) :
    ¬G.IsRegularOfDegree 3 := by
  intro cub
  have bound := SubcubicPowerTwoForcing.bound G (fun a=>(cub a).le)
  have p := PowerPositiveConsequences.power_pos G
  have e : CographPSD.forcingNumber G 2=1 := by omega
  exact two_forcing_not_one G cub e

theorem row5503 (h : 8*power G = TriangleFreeTriameter.triameter G+3) : ¬G.IsBipartite := by
  intro b
  have one := MaximumMatchingAugment.odd_bipartite_triameter_le_one G b (by omega)
  omega

/-- Average degree is 2|E|/|V|. These two hypotheses are cleared of
denominators; on trees the denominators are positive. -/
theorem row5509 (h : Fintype.card V * power G ≤ G.edgeFinset.card) : ¬G.IsTree := by
  intro t
  let : Nonempty V := t.connected.nonempty
  have p := PowerPositiveConsequences.power_pos G
  have n : 0<Fintype.card V := Fintype.card_pos
  have e := t.card_edgeFinset
  have b := Nat.mul_le_mul_left (Fintype.card V) p
  rw [Nat.mul_one] at b
  omega

theorem row5508 (h : 10*(Fintype.card V * power G) ≤ 2*G.edgeFinset.card+8*Fintype.card V) :
    ¬G.IsTree := by
  intro t
  let : Nonempty V := t.connected.nonempty
  have p := PowerPositiveConsequences.power_pos G
  have n : 0<Fintype.card V := Fintype.card_pos
  have e := t.card_edgeFinset
  have b := Nat.mul_le_mul_left (Fintype.card V) p
  rw [Nat.mul_one] at b
  omega

#print axioms row5502
#print axioms row5503
#print axioms row5508
#print axioms row5509
end PowerParityTreeRows
