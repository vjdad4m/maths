import SubcubicPowerTwoForcing
import OuterConnectedColor

namespace PowerPositiveConsequences
open SimpleGraph Finset
open AutoGraphPowerBurning (power Observed)
open private clique_small from OuterConnectedColor
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem power_pos : 1≤power G := by
  have ex : {n | ∃ S : Finset V,n=S.card ∧ ∀ v,Observed G S v}.Nonempty :=
    ⟨_,univ,rfl,fun _=>Observed.root (mem_univ _)⟩
  obtain ⟨S,h,all⟩ := Nat.sInf_mem ex
  obtain ⟨a⟩ := ‹Nonempty V›
  obtain ⟨s,hs,_⟩ := SubcubicPowerTwoForcing.reaches_seed G (all a)
  change power G=S.card at h
  have ne : 0<S.card := card_pos.mpr ⟨s,hs⟩
  omega

theorem row5478 (h : (↑(2*power G):ℕ∞)<G.chromaticNumber) : ¬G.IsBipartite := by
  intro b
  have c := chromaticNumber_le_two_iff_isBipartite.mpr b
  have q : 2*power G<2 := by exact_mod_cast h.trans_le c
  have p := power_pos G
  omega

theorem row5479 (h : 2*power G<G.cliqueNum) : ¬G.IsBipartite := by
  intro b
  have c := chromaticNumber_le_two_iff_isBipartite.mpr b
  have q : G.cliqueNum≤2 := by exact_mod_cast G.cliqueNum_le_chromaticNumber.trans c
  have p := power_pos G
  omega

theorem row5480 (h : 2*power G<G.cliqueNum) : ¬G.CliqueFree 3 := by
  intro f
  have q := clique_small G f
  have p := power_pos G
  omega

theorem row5483 (h : 3*power G<G.cliqueNum) : ¬G.CliqueFree 4 := by
  intro f
  have q := clique_small G f
  have p := power_pos G
  omega

#print axioms row5478
#print axioms row5479
#print axioms row5480
#print axioms row5483
end PowerPositiveConsequences
