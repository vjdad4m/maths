import CherryForcing
import AutoGraphForge373

namespace OrdinaryForcingPSD
open SimpleGraph Finset
open AutoGraphForge373 (round step WhiteConnected PSDSet)

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
theorem aging (S : Finset V) : Monotone (round G S) :=
  monotone_nat_of_le_succ (fun _ _ h=>Or.inl h)

theorem at_one_round (S : Finset V) (P : V→Prop)
    (event : ∀ v,P v→∃ n,v∈round G S n) :
    ∃ n,∀ v,P v→v∈round G S n := by
  classical
  have t (v : V) : ∃ n,P v→v∈round G S n := by
    by_cases h : P v
    · obtain ⟨n,k⟩ := event v h
      exact ⟨n,fun _=>k⟩
    · exact ⟨0,fun h'=>(h h').elim⟩
  choose time ht using t
  refine ⟨∑ v,time v,fun v q=>?_⟩
  exact aging G S (single_le_sum (fun w _=>Nat.zero_le (time w)) (mem_univ v)) (ht v q)

theorem ordinary_to_psd (S : Finset V) (h : CherryForcing.Forces G S) : PSDSet G S := by
  classical
  let X : Set V := {v | ∃ n,v∈round G S n}
  have st : CherryForcing.Stable G X := by
    intro u hu v uv rest
    obtain ⟨j,hj⟩ := hu
    obtain ⟨k,hk⟩ := at_one_round G S (fun w=>G.Adj u w ∧ w≠v)
      (fun w h=>rest w h.1 h.2)
    by_contra hv
    let N := max j k
    have huN : u∈round G S N := aging G S (le_max_left _ _) hj
    have hvN : v∉round G S N := fun q=>hv ⟨N,q⟩
    have blue : v∈round G S (N+1) := by
      refine Or.inr ⟨hvN,u,huN,uv,?_⟩
      intro w uw comp
      by_contra no
      obtain ⟨_,nw,_⟩ := comp
      exact nw (aging G S (le_max_right _ _) (hk w ⟨uw,no⟩))
    exact hv ⟨N+1,blue⟩
  have all := h X (fun v q=>⟨0,q⟩) st
  obtain ⟨n,hn⟩ := at_one_round G S (fun _=>True) (fun v _=>all v)
  exact ⟨n,fun v=>hn v trivial⟩

#print axioms ordinary_to_psd
end OrdinaryForcingPSD
