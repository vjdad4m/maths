import ShortDomination
import ShortBurning
import CompleteBipartiteZ

/-! The three regular triameter bounds are simultaneously sharp on
K₃,₃, and all fail without regularity on the three-leaf star. -/
namespace DiameterTwo
open Finset SimpleGraph
open PlanarComplementForcing.Bipartite (G side V)
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

private theorem bip_connected {p q : ℕ} (hp : 0<p) (hq : 0<q) : (G p q).Connected := by
  let L : V p q := .inl ⟨0,hp⟩
  let R : V p q := .inr ⟨0,hq⟩
  let : Nonempty (V p q) := ⟨L⟩
  have E : (G p q).Adj L R := by change false≠true; decide
  have paths (v : V p q) : (G p q).Reachable L v := by
    rcases v with x|y
    · have Rn : (G p q).Adj R (.inl x) := by change true≠false; decide
      exact E.reachable.trans Rn.reachable
    · have Ln : (G p q).Adj L (.inr y) := by change false≠true; decide
      exact Ln.reachable
  exact ⟨fun a b=>(paths a).symm.trans (paths b)⟩

private theorem bip_small {p q : ℕ} : Small (G p q) :=
  CographDistances.finite_dist_le_two (PlanarComplementForcing.Bipartite.cograph p q)

private theorem leaves_three {p : ℕ} : TripleIndependent (G p 3) := by
  refine ⟨Sum.inr 0,Sum.inr 1,Sum.inr 2,?_,?_,?_,?_,?_,?_⟩
  · intro h; exact (by decide : (0:Fin 3)≠1) (Sum.inr.inj h)
  · intro h; exact (by decide : (0:Fin 3)≠2) (Sum.inr.inj h)
  · intro h; exact (by decide : (1:Fin 3)≠2) (Sum.inr.inj h)
  all_goals change ¬(true≠true); decide

private def two_roman (v : V 3 3) : ℕ := if v=Sum.inl 0∨v=Sum.inr 0 then 2 else 0
private theorem two_roman_ok : Roman (G 3 3) two_roman := by unfold Roman; decide
private theorem two_roman_weight : (∑v,two_roman v)=4 := by decide

theorem k33_sharp :
    CographDistances.triameter (G 3 3)=6 ∧ SlaterResidue.slaterNumber (G 3 3)=2 ∧
    romanNumber (G 3 3)=4 ∧ BurningForts.legalBurning (G 3 3)=3 := by
  let H := G 3 3
  let : Nontrivial (V 3 3) := ⟨⟨Sum.inl 0,Sum.inr 0,by simp⟩⟩
  have conn : H.Connected := bip_connected (by decide) (by decide)
  have small : Small H := bip_small
  have reg : ∀u : V 3 3,H.degree u=3 := by change ∀u : V 3 3,(G 3 3).degree u=3; decide
  have tr : CographDistances.triameter H=6 := (six_iff H conn small).mpr leaves_three
  have sLow := three_times_slater H small reg
  have rLow := roman_times_three H conn small reg
  have sUp : SlaterResidue.slaterNumber H≤2 := by
    let S : Finset (V 3 3) := {Sum.inl 0,Sum.inr 0}
    have hS : SlaterResidue.SlaterWitness H S := by
      unfold SlaterResidue.SlaterWitness
      change Fintype.card (V 3 3)≤∑ v∈S,((G 3 3).degree v+1)
      decide
    have cs : S.card=2 := by decide
    exact Nat.sInf_le (s:={n | ∃ S : Finset (V 3 3),S.card=n ∧ SlaterResidue.SlaterWitness H S})
      ⟨S,cs,hS⟩
  have rUp : romanNumber H≤4 :=
    Nat.sInf_le (s:={n | ∃ f : V 3 3→ℕ,(∑v,f v)=n ∧ Roman H f}) ⟨_,two_roman_weight,two_roman_ok⟩
  have lb : BurningForts.legalBurning H=3 := by
    rw [legal_burning_exact H conn small]
    have no : ¬∃ a : V 3 3,Fintype.card (V 3 3)≤H.degree a+2 := by
      rintro ⟨a,ha⟩
      rw [reg] at ha
      exact (by decide : ¬Fintype.card (V 3 3)≤3+2) ha
    rw [if_neg no]
  change CographDistances.triameter H=6 ∧ SlaterResidue.slaterNumber H=2 ∧
    romanNumber H=4 ∧ BurningForts.legalBurning H=3
  exact ⟨tr,by omega,by omega,lb⟩

private def star_roman (v : V 1 3) : ℕ := if v=Sum.inl 0 then 2 else 0
private theorem star_roman_ok : Roman (G 1 3) star_roman := by unfold Roman; decide
private theorem star_roman_weight : (∑v,star_roman v)=2 := by decide

theorem star_without_regularity :
    CographDistances.triameter (G 1 3)=6 ∧
    SlaterResidue.slaterNumber (G 1 3)≤1 ∧ romanNumber (G 1 3)≤2 ∧
    BurningForts.legalBurning (G 1 3)=2 := by
  let : Nontrivial (V 1 3) := ⟨⟨Sum.inl 0,Sum.inr 0,by simp⟩⟩
  let H := G 1 3
  have conn : H.Connected := bip_connected (by decide) (by decide)
  have sm : Small H := bip_small
  have tr : CographDistances.triameter H=6 := (six_iff H conn sm).mpr leaves_three
  let S : Finset (V 1 3) := {Sum.inl 0}
  have hw : SlaterResidue.SlaterWitness H S := by
    unfold SlaterResidue.SlaterWitness
    change Fintype.card (V 1 3)≤∑ v∈S,((G 1 3).degree v+1)
    decide
  have t : SlaterResidue.slaterNumber H≤1 := Nat.sInf_le
    (s:={n | ∃ S : Finset (V 1 3),S.card=n ∧ SlaterResidue.SlaterWitness H S}) ⟨S,card_singleton _,hw⟩
  have r : romanNumber H≤2 := Nat.sInf_le
    (s:={n | ∃ f : V 1 3→ℕ,(∑v,f v)=n ∧ Roman H f}) ⟨_,star_roman_weight,star_roman_ok⟩
  have b : BurningForts.legalBurning H=2 := by
    rw [legal_burning_exact H conn sm]
    have yes : ∃ a : V 1 3,Fintype.card (V 1 3)≤H.degree a+2 :=
      ⟨Sum.inl 0,by change Fintype.card (V 1 3)≤(G 1 3).degree (.inl 0)+2; decide⟩
    rw [if_pos yes]
  exact ⟨tr,t,r,b⟩

#print axioms k33_sharp
#print axioms star_without_regularity
end DiameterTwo
