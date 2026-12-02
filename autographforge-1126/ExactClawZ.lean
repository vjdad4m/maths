import ExactClawKForcing

/-! Connected zero forcing agrees with ordinary zero forcing on the
connected claw-free cographs, with a closed-form value. -/
namespace PlanarComplementForcing
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem blue_to_forces {S : Finset V} (all : ∀ v,∃ t,Blue G S t v) :
    TriangleForcing.Forces G 1 S := by
  intro X SX stable
  have within (n : ℕ) {v : V} (h : Blue G S n v) : v∈X := by
    induction n generalizing v with
    | zero => exact SX h
    | succ n ih =>
      rcases h with z|⟨u,uh,uv,unique⟩
      · exact ih z
      · have sub : (G.neighborFinset u)\X⊆{v} := by
          intro w hw
          obtain ⟨e,off⟩ := mem_sdiff.mp hw
          exact mem_singleton.mpr (unique w ((G.mem_neighborFinset u w).mp e) (fun h=>off (ih h)))
        have C := card_le_card sub
        rw [card_singleton] at C
        exact stable u (ih uh) C ((G.mem_neighborFinset u v).mpr uv)
  exact eq_univ_of_forall (fun v=>by obtain ⟨t,h⟩ := all v; exact within t h)

private theorem universal_degree_ceiling :
    G.maxDegree≤Fintype.card V-1 := by
  apply G.maxDegree_le_of_forall_degree_le
  intro u
  have sub : G.neighborFinset u⊆(univ : Finset V).erase u := by
    intro v hv
    exact mem_erase.mpr ⟨((G.mem_neighborFinset u v).mp hv).ne.symm,mem_univ _⟩
  simpa [card_neighborFinset_eq_degree] using card_le_card sub

private theorem capacity_two : maxCapacity G 1≤2 := by
  apply Finset.sup_le
  intro a _
  exact Nat.add_le_add (min_le_left _ _) (min_le_left _ _)

private theorem capacity_one (complete : ¬∃ a b,Gᶜ.Adj a b) : maxCapacity G 1≤1 := by
  apply Finset.sup_le
  intro a _
  have none : Gᶜ.neighborFinset a=∅ := by
    ext v
    exact iff_of_false (fun h=>complete ⟨a,v,(Gᶜ.mem_neighborFinset _ _).mp h⟩) (notMem_empty _)
  have D : Gᶜ.degree a=0 := by rw [←card_neighborFinset_eq_degree,none,card_empty]
  change min 1 (G.degree a)+min 1 (Gᶜ.degree a)≤1
  simpa [D] using min_le_left 1 (G.degree a)

theorem connected_zero_exact [Nontrivial V] (conn : G.Connected) (claw : ClawFree G)
    (cograph : CographBurning.Cograph G) :
    number G=Fintype.card V-(if ∃ a b,Gᶜ.Adj a b then 2 else 1) := by
  classical
  have d := CographBurning.complement_disconnected conn cograph
  have low {j : ℕ} (cc : maxCapacity G 1≤j) {S : Finset V} (h : ConnectedForces G S) :
      Fintype.card V-j≤S.card := by
    have H := (white_bound G 1 d claw cograph (blue_to_forces G h.2)).trans cc
    have T := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ] at T
    omega
  by_cases nc : ∃ a b,Gᶜ.Adj a b
  · rw [if_pos nc]
    obtain ⟨S,h,sz⟩ := noncomplete_upper G d claw nc
    let A : Set ℕ := {n | ∃ D : Finset V,ConnectedForces G D ∧ D.card=n}
    have is : (Fintype.card V-2)∈A := ⟨S,h,sz⟩
    obtain ⟨T,Tc,Tn⟩ := Nat.sInf_mem (s:=A) ⟨_,is⟩
    have l := low (capacity_two G) Tc
    change T.card=number G at Tn
    rw [Tn] at l
    exact le_antisymm (Nat.sInf_le is) l
  · rw [if_neg nc]
    obtain ⟨a,b,ab⟩ := ‹Nontrivial V›.exists_pair_ne
    have U : Universal G a := by
      intro c ca
      by_contra ng
      exact nc ⟨a,c,ca.symm,ng⟩
    obtain ⟨S,h,sz⟩ := universal_set G U
    have e : S.card=Fintype.card V-1 :=
      le_antisymm (sz.trans (universal_degree_ceiling G)) (low (capacity_one G nc) h)
    let A : Set ℕ := {n | ∃ D : Finset V,ConnectedForces G D ∧ D.card=n}
    have is : (Fintype.card V-1)∈A := ⟨S,h,e⟩
    obtain ⟨T,Tc,Tn⟩ := Nat.sInf_mem (s:=A) ⟨_,is⟩
    have l := low (capacity_one G nc) Tc
    change T.card=number G at Tn
    rw [Tn] at l
    exact le_antisymm (Nat.sInf_le is) l

private theorem degree_at_least_one (H : SimpleGraph V) [DecidableRel H.Adj]
    {a b : V} (ab : H.Adj a b) : 1≤H.degree a := by
  rw [←card_neighborFinset_eq_degree]
  exact card_pos.mpr ⟨b,(H.mem_neighborFinset a b).mpr ab⟩

theorem connected_zero_eq_ordinary [Nontrivial V] (conn : G.Connected) (claw : ClawFree G)
    (cograph : CographBurning.Cograph G) :
    number G=TriangleForcing.forcingNumber G 1 := by
  classical
  rw [connected_zero_exact G conn claw cograph,normalized_exact G 1 conn claw cograph]
  congr 1
  by_cases nc : ∃ a b,Gᶜ.Adj a b
  · rw [if_pos nc]
    obtain ⟨a,b,ab⟩ := nc
    obtain ⟨u,au⟩ := conn.preconnected.exists_adj_of_nontrivial a
    have H : capacity G 1 a=2 := by
      unfold capacity
      rw [min_eq_left (degree_at_least_one G au),min_eq_left (degree_at_least_one Gᶜ ab)]
    exact le_antisymm (H ▸ cap_le_max G 1 a) (capacity_two G)
  · rw [if_neg nc]
    obtain ⟨a,b,ab⟩ := ‹Nontrivial V›.exists_pair_ne
    have Gof : G.Adj a b := by by_contra ng; exact nc ⟨a,b,ab,ng⟩
    have h : 1≤capacity G 1 a := by
      unfold capacity
      rw [min_eq_left (degree_at_least_one G Gof)]
      omega
    exact le_antisymm (h.trans (cap_le_max G 1 a)) (capacity_one G nc)

#print axioms connected_zero_eq_ordinary
#print axioms connected_zero_exact
end PlanarComplementForcing
