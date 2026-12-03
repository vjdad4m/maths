import CubicResidueLower
import MatchingInduceLift

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal

universe u

private theorem residue_bound_components_aux (n : ℕ) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V=n → G.IsRegularOfDegree 3 →
      ∃ M : Family V,M⊆edges G ∧ Matching M ∧ 3*((n+3)/4)≤2*M.card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G _ hn degree
    classical
    by_cases zero : n=0
    · exact ⟨∅,empty_subset _,by simp [Matching],by simp [zero]⟩
    by_cases conn : G.Connected
    · obtain ⟨M,m⟩ := exists_maximum G
      have b := row5068_connected G m ((Fintype.card V+3)/4) degree conn
        (CubicResidue.replay_cubic_order G degree)
      exact ⟨M,m.1,m.2.1,by simpa [hn] using b⟩
    have pos : 0<Fintype.card V := by omega
    let : Nonempty V := Fintype.card_pos_iff.mp pos
    obtain ⟨a⟩ := ‹Nonempty V›
    have h : ∃ b,¬G.Reachable a b := by
      by_contra! h
      exact conn ⟨fun x y=>(h x).symm.trans (h y)⟩
    obtain ⟨b,ab⟩ := h
    let C := G.connectedComponentMk a
    let S := C.supp
    let : Fintype S := Fintype.ofFinite _
    let : Fintype (Sᶜ : Set V) := Fintype.ofFinite _
    have aS : a∈S := ConnectedComponent.connectedComponentMk_mem
    have bS : b∉S := by
      intro hb
      exact ab ((ConnectedComponent.exact hb).symm)
    have sn : 0<Fintype.card S := Fintype.card_pos_iff.mpr ⟨⟨a,aS⟩⟩
    have cn : 0<Fintype.card (Sᶜ : Set V) := Fintype.card_pos_iff.mpr ⟨⟨b,bS⟩⟩
    have ca : Fintype.card S+Fintype.card (Sᶜ : Set V)=n := by
      rw [←hn]
      simpa only [←Nat.card_coe_set_eq,Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl S
    have Sclose (x) (hx : x∈S) (y) (e : G.Adj x y) : y∈S :=
      (C.mem_supp_congr_adj e).mp hx
    have Scclose (x) (hx : x∈Sᶜ) (y) (e : G.Adj x y) : y∈Sᶜ :=
      fun hy=>hx (Sclose y hy x e.symm)
    have degS : (G.induce S).IsRegularOfDegree 3 :=
      fun x=>(degree_induce_closed G S Sclose x).trans (degree x.val)
    have degC : (G.induce Sᶜ).IsRegularOfDegree 3 :=
      fun x=>(degree_induce_closed G Sᶜ Scclose x).trans (degree x.val)
    obtain ⟨A,sa,ma,ba⟩ := ih (Fintype.card S) (by omega) (G.induce S) rfl degS
    obtain ⟨B,sb,mb,bb⟩ := ih (Fintype.card (Sᶜ : Set V)) (by omega) (G.induce Sᶜ) rfl degC
    obtain ⟨Q,sq,mq,qc⟩ := join_induced_matchings G S sa ma sb mb
    exact ⟨Q,sq,mq,by omega⟩

theorem row5068 {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : Family V} (m : IsMaximum G M)
    (r : ℕ) (degree : G.IsRegularOfDegree 3)
    (replay : CubicResidue.Replay ((univ : Finset V).val.map (fun v=>G.degree v)) r) :
    3*r≤2*M.card := by
  obtain ⟨Q,hq,mq,b⟩ := residue_bound_components_aux _ G rfl degree
  have cap := m.2.2 Q hq mq
  have res := CubicResidue.exact_cubic_order G degree replay
  omega

#print axioms row5068
end MaximumMatchingAugment
