import CographPSD
import AutoGraphForge373

namespace SubcubicPowerTwoForcing
open SimpleGraph Finset
open AutoGraphPowerBurning (power Observed)
open private spreads from CographPSD

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

theorem reaches_seed {S : Finset V} {v : V} (h : Observed G S v) :
    ∃ s∈S,G.Reachable s v := by
  induction h with
  | @root v h => exact ⟨v,h,.rfl⟩
  | @neighbor v w hm e => exact ⟨w,hm,e.symm.reachable⟩
  | @force v w vw wObs rest ih _ =>
    obtain ⟨s,hm,reach⟩ := ih
    exact ⟨s,hm,reach.trans vw.symm.reachable⟩

theorem witness (cap : ∀ a,G.degree a≤3) {S : Finset V} (all : ∀ v,Observed G S v) :
    ∃ T : Finset V,T.card≤2*S.card ∧ CographPSD.Forces G 2 T := by
  classical
  have choice (s : V) : ∃ t,G.Adj s t ∨ (s=t ∧ ∀ v,¬G.Adj s v) := by
    by_cases q : ∃ v,G.Adj s v
    · obtain ⟨v,e⟩ := q
      exact ⟨v,.inl e⟩
    · exact ⟨s,.inr ⟨rfl,fun _ e=>q ⟨_,e⟩⟩⟩
  choose pick hp using choice
  let T := S∪S.image pick
  have size : T.card≤2*S.card := by
    have im : (S.image pick).card≤S.card := card_image_le
    exact (card_union_le _ _).trans (by omega)
  refine ⟨T,size,?_⟩
  intro X inc st
  apply eq_univ_of_forall
  intro v
  obtain ⟨s,hs,r⟩ := reaches_seed G (all v)
  have ss : s∈X := inc (mem_union_left _ hs)
  rcases hp s with e|⟨_,isolated⟩
  · have tt : pick s∈X := inc (mem_union_right _ (mem_image_of_mem _ hs))
    have cover : ((G.neighborFinset s)\X)⊆(G.neighborFinset s).erase (pick s) := by
      intro q hq
      obtain ⟨qn,qx⟩ := mem_sdiff.mp hq
      exact mem_erase.mpr ⟨fun h=>qx (h.symm ▸ tt),qn⟩
    have low := card_le_card cover
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr e),card_neighborFinset_eq_degree] at low
    have c := cap s
    exact spreads G cap st r ⟨ss,st s ss (by omega)⟩
  · have e : s=v := by
      obtain ⟨w⟩ := r
      cases w with
      | nil => rfl
      | cons a _ => exact (isolated _ a).elim
    exact e ▸ ss

theorem bound (cap : ∀ a,G.degree a≤3) : CographPSD.forcingNumber G 2≤2*power G := by
  have ex : {n | ∃ S : Finset V,n=S.card ∧ ∀ v,Observed G S v}.Nonempty :=
    ⟨_,univ,rfl,fun _=>Observed.root (mem_univ _)⟩
  obtain ⟨S,eq,h⟩ := Nat.sInf_mem ex
  change power G=S.card at eq
  obtain ⟨T,c,t⟩ := witness G cap h
  have b : CographPSD.forcingNumber G 2≤T.card :=
    Nat.sInf_le (s:={n | ∃ W : Finset V,W.card=n ∧ CographPSD.Forces G 2 W}) ⟨T,rfl,t⟩
  omega

theorem row5482 (h : 2*power G<CographPSD.forcingNumber G 2) : ¬∀ a,G.degree a≤3 :=
  fun cap=>(bound G cap).not_gt h

#print axioms bound
#print axioms row5482
end SubcubicPowerTwoForcing
