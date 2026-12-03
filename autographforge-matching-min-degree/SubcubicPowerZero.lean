import OrdinaryForcingPSD
import CographPSD
import PowerPositiveConsequences
import TreePSDOne

namespace SubcubicPowerZero
open SimpleGraph Finset
open AutoGraphPowerBurning (power Observed)
open AutoGraphForge373 (psd)
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def zero :=
  sInf {n | ∃ S : Finset V,S.card=n ∧ CherryForcing.Forces G S}

private theorem to_finset {S : Finset V} (h : CherryForcing.Forces G S) :
    CographPSD.Forces G 1 S := by
  classical
  intro X inc st
  apply eq_univ_of_forall
  apply h (X:Set V) inc
  intro a ha b e other
  have sub : (G.neighborFinset a)\X⊆({b}:Finset V) := by
    intro w hw
    obtain ⟨nb,no⟩ := mem_sdiff.mp hw
    exact mem_singleton.mpr (by by_contra q; exact no (other w ((G.mem_neighborFinset _ _).mp nb) q))
  have small := card_le_card sub
  rw [card_singleton] at small
  exact st a ha small ((G.mem_neighborFinset _ _).mpr e)

/-- At each power seed retain at least one adjacent vertex, when there
is one, and omit at most one neighbor. This yields an ordinary forcing
set of size at most the degree cap times the power seed count. -/
theorem power_seed_witness_degree {D : ℕ} (minD : 2≤D) (cap : ∀ a,G.degree a≤D) {S : Finset V}
    (seen : ∀ a,Observed G S a) :
    ∃ T : Finset V,T.card≤D*S.card ∧ CherryForcing.Forces G T ∧
      (∀ a∈T,(∃ b,G.Adj a b) → ∃ b∈T,G.Adj a b) := by
  classical
  have design (v : V) : ∃ T : Finset V,T⊆G.neighborFinset v ∧ T.card≤D-1 ∧
      (G.neighborFinset v\T).card≤1 ∧
      ((∃ b,G.Adj v b) → T.Nonempty) := by
    by_cases small : G.degree v≤D-1
    · exact ⟨G.neighborFinset v,Subset.rfl,by rw [card_neighborFinset_eq_degree]; exact small,
        by simp,fun ⟨b,e⟩=>⟨b,(G.mem_neighborFinset _ _).mpr e⟩⟩
    · have eq : G.degree v=D := by have hi := cap v; omega
      obtain ⟨a,e⟩ := (G.degree_pos_iff_exists_adj v).mp (by omega)
      have m := (G.mem_neighborFinset _ _).mpr e
      let T := (G.neighborFinset v).erase a
      have size : T.card=D-1 := by rw [card_erase_of_mem m,card_neighborFinset_eq_degree,eq]
      have diff : (G.neighborFinset v)\T⊆({a}:Finset V) := by
        intro b hb
        obtain ⟨bv,bt⟩ := mem_sdiff.mp hb
        exact mem_singleton.mpr (by by_contra q; exact bt (mem_erase.mpr ⟨q,bv⟩))
      exact ⟨T,erase_subset _ _,size.le,(card_le_card diff).trans (by simp),
        fun _=>card_pos.mp (by omega)⟩
  choose B sub size shortage nonempty using design
  let T := S∪S.biUnion B
  have cost : T.card≤D*S.card := by
    have d : (S.biUnion B).card≤(D-1)*S.card := calc
      _ ≤ ∑ v∈S,(B v).card := card_biUnion_le
      _ ≤ ∑ _v∈S,(D-1) := sum_le_sum (fun v _=>size v)
      _ = _ := by simp [Nat.mul_comm]
    calc
      _ ≤ S.card+(S.biUnion B).card := card_union_le _ _
      _ ≤ S.card+(D-1)*S.card := Nat.add_le_add_left d _
      _ = (1+(D-1))*S.card := by rw [Nat.add_mul,Nat.one_mul]
      _ = D*S.card := by congr 1; omega
  refine ⟨T,cost,?_,?_⟩
  · intro X inc stable
    have blue (v : V) (hv : v∈S) : v∈X := inc (mem_union_left _ hv)
    have near {s a : V} (ss : s∈S) (e : G.Adj s a) : a∈X := by
      by_contra no
      have obs (v : V) (vb : v∈B s) : v∈X :=
        inc (mem_union_right _ (mem_biUnion.mpr ⟨s,ss,vb⟩))
      apply no
      apply stable s (blue s ss) a e
      intro b sb ba
      by_contra out
      let R := G.neighborFinset s\B s
      have aR : a∈R := mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr e,fun m=>no (obs _ m)⟩
      have bR : b∈R := mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr sb,fun m=>out (obs _ m)⟩
      exact ba (card_le_one.mp (shortage s) _ bR _ aR)
    intro v
    induction seen v with
    | @root u h => exact blue u h
    | @neighbor u w m e => exact near m e.symm
    | @force u w e obs rest ih all => exact stable w ih u e.symm all
  · intro a ha existsNeighbor
    rcases mem_union.mp ha with as|inUnion
    · obtain ⟨b,bb⟩ := nonempty a existsNeighbor
      exact ⟨b,mem_union_right _ (mem_biUnion.mpr ⟨a,as,bb⟩),
        (G.mem_neighborFinset _ _).mp (sub a bb)⟩
    · obtain ⟨s,ss,ab⟩ := mem_biUnion.mp inUnion
      exact ⟨s,mem_union_left _ ss,((G.mem_neighborFinset _ _).mp (sub s ab)).symm⟩

private theorem min_power :
    ∃ S : Finset V,power G=S.card ∧ ∀ v,Observed G S v := by
  apply Nat.sInf_mem (s:={n | ∃ S : Finset V,n=S.card ∧ ∀ v,Observed G S v})
  exact ⟨_,univ,rfl,fun _=>Observed.root (mem_univ _)⟩

theorem zero_bound_degree {D : ℕ} (minD : 2≤D) (cap : ∀ a,G.degree a≤D) : zero G≤D*power G := by
  obtain ⟨S,sz,h⟩ := min_power G
  obtain ⟨T,ct,t,_⟩ := power_seed_witness_degree G minD cap h
  have q : zero G≤T.card :=
    Nat.sInf_le (s:={n | ∃ W : Finset V,W.card=n ∧ CherryForcing.Forces G W}) ⟨T,rfl,t⟩
  exact q.trans (sz.symm ▸ ct)

theorem psd_bound_degree {D : ℕ} (minD : 2≤D) (cap : ∀ a,G.degree a≤D) : psd G≤D*power G := by
  obtain ⟨S,sz,h⟩ := min_power G
  obtain ⟨T,ct,t,_⟩ := power_seed_witness_degree G minD cap h
  have q : psd G≤T.card :=
    Nat.sInf_le (s:={n | ∃ W : Finset V,n=W.card ∧ AutoGraphForge373.PSDSet G W})
      ⟨T,rfl,OrdinaryForcingPSD.ordinary_to_psd G _ t⟩
  exact q.trans (sz.symm ▸ ct)

theorem total_bound_degree {D : ℕ} (minD : 2≤D) (cap : ∀ a,G.degree a≤D) : CographPSD.totalForcingNumber G≤D*power G := by
  by_cases iso : ∃ v,∀ u,¬G.Adj v u
  · obtain ⟨v,hv⟩ := iso
    have impossible : {n | ∃ S : Finset V,S.card=n ∧ CographPSD.TotalForces G S}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro n ⟨S,_,force,internal⟩
      by_cases vh : v∈S
      · obtain ⟨u,_,e⟩ := internal v vh
        exact hv _ e
      · let X := (univ : Finset V).erase v
        have small : S⊆X := fun w wm=>mem_erase.mpr ⟨fun q=>vh (q ▸ wm),mem_univ _⟩
        have st : CographPSD.Stable G 1 X := by
          intro w wm _ u hu
          have near := (G.mem_neighborFinset _ _).mp hu
          refine mem_erase.mpr ⟨fun q=>hv w (q ▸ near.symm),mem_univ _⟩
        exact (notMem_erase v _) ((force X small st).symm ▸ mem_univ v)
    unfold CographPSD.totalForcingNumber
    rw [impossible,Nat.sInf_empty]
    omega
  · obtain ⟨S,sz,h⟩ := min_power G
    obtain ⟨T,ct,t,ne⟩ := power_seed_witness_degree G minD cap h
    have good : CographPSD.TotalForces G T := by
      refine ⟨to_finset G t,fun v mv=>ne v mv ?_⟩
      by_contra! h
      exact iso ⟨v,h⟩
    have q : CographPSD.totalForcingNumber G≤T.card :=
      Nat.sInf_le (s:={n | ∃ W : Finset V,W.card=n ∧ CographPSD.TotalForces G W}) ⟨T,rfl,good⟩
    exact q.trans (sz.symm ▸ ct)


theorem power_seed_witness (cap : ∀ a,G.degree a≤3) {S : Finset V}
    (seen : ∀ a,Observed G S a) :
    ∃ T : Finset V,T.card≤3*S.card ∧ CherryForcing.Forces G T ∧
      (∀ a∈T,(∃ b,G.Adj a b) → ∃ b∈T,G.Adj a b) :=
  power_seed_witness_degree G (by decide : 2≤3) cap seen

theorem zero_bound (cap : ∀ a,G.degree a≤3) : zero G≤3*power G :=
  zero_bound_degree G (by decide : 2≤3) cap

theorem psd_bound (cap : ∀ a,G.degree a≤3) : psd G≤3*power G :=
  psd_bound_degree G (by decide : 2≤3) cap

theorem total_bound (cap : ∀ a,G.degree a≤3) : CographPSD.totalForcingNumber G≤3*power G :=
  total_bound_degree G (by decide : 2≤3) cap

theorem row5485 [Nonempty V] (small : 3*power G<G.maxDegree) : ¬∀ a,G.degree a≤3 := by
  intro cap
  have ps := PowerPositiveConsequences.power_pos G
  have d := G.maxDegree_le_of_forall_degree_le 3 cap
  omega

theorem row5484 [Nonempty V] (h : 3*power G<G.maxDegree) : ¬G.IsRegularOfDegree 3 :=
  fun cubic=>row5485 G h (fun a=>(cubic a).le)

theorem row5486 (h : 3*power G<psd G) : ¬∀ a,G.degree a≤3 :=
  fun cap=>(psd_bound G cap).not_gt h

theorem row5488 (h : 3*power G<CographPSD.totalForcingNumber G) : ¬∀ a,G.degree a≤3 :=
  fun cap=>(total_bound G cap).not_gt h

theorem row5487 (h : 3*power G<CographPSD.totalForcingNumber G) : ¬G.IsRegularOfDegree 3 :=
  fun cubic=>row5488 G h (fun a=>(cubic a).le)

theorem row5491 (h : 3*power G<zero G) : ¬∀ a,G.degree a≤3 :=
  fun cap=>(zero_bound G cap).not_gt h

theorem row5498 (h : power G<psd G) : ¬G.IsTree := by
  intro t
  have : Nonempty V := t.connected.nonempty
  have p := PowerPositiveConsequences.power_pos G
  have z := TreePSDOne.exact_one G t
  omega

#print axioms zero_bound_degree
#print axioms psd_bound_degree
#print axioms total_bound_degree
#print axioms row5484
#print axioms row5485
#print axioms row5486
#print axioms row5487
#print axioms row5488
#print axioms row5491
#print axioms row5498
end SubcubicPowerZero
