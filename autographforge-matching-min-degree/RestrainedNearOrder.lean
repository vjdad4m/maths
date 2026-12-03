import RestrainedOrderBasis
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace MaximumMatchingAugment.RestrainedNearOrder
open SimpleGraph Finset
open NonplanarRestrainedOrder (Restrained number)

theorem clique_forces_gap {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {K : Finset V} (cl : G.IsNClique 4 K) : number G+3≤Fintype.card V := by
  classical
  obtain ⟨S,sub,sc⟩ := exists_subset_card_eq (show 3≤K.card by rw [cl.card_eq]; decide)
  have size := card_le_univ K
  rw [cl.card_eq] at size
  have c : (K\S).Nonempty := by
    apply card_pos.mp
    rw [card_sdiff_of_subset sub,cl.card_eq,sc]
    decide
  obtain ⟨r,rr⟩ := c
  obtain ⟨rK,rS⟩ := mem_sdiff.mp rr
  have ok : Restrained G Sᶜ := by
    intro x h
    have xx : x∈S := Classical.byContradiction fun no=>h (mem_compl.mpr no)
    have nz : (S.erase x).Nonempty := by
      apply card_pos.mp
      rw [card_erase_of_mem xx,sc]
      decide
    obtain ⟨y,yy⟩ := nz
    obtain ⟨yx,yS⟩ := mem_erase.mp yy
    exact ⟨⟨r,mem_compl.mpr rS,cl.isClique (sub xx) rK (fun e=>rS (e ▸ xx))⟩,
      ⟨y,fun hm=>(mem_compl.mp hm) yS,cl.isClique (sub xx) (sub yS) yx.symm⟩⟩
  have lb : number G≤(Sᶜ:Finset V).card :=
    Nat.sInf_le (s:={n | ∃ D : Finset V,D.card=n ∧ Restrained G D}) ⟨Sᶜ,rfl,ok⟩
  rw [card_compl,sc] at lb
  omega

theorem row5324 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : Fintype.card V≤number G+2) : G.CliqueFree 4 := by
  intro K cl
  have q := clique_forces_gap G cl
  omega

#print axioms row5324
end MaximumMatchingAugment.RestrainedNearOrder
