import CubicResidueComponents
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal

universe u

private theorem matching_ratio_components_aux (n : ℕ) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V=n → G.IsRegularOfDegree 3 →
      ∃ M : Family V,M⊆edges G ∧ Matching M ∧ 7*n≤16*M.card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G _ hn degree
    classical
    by_cases zero : n=0
    · exact ⟨∅,empty_subset _,by simp [Matching],by simp [zero]⟩
    by_cases conn : G.Connected
    · obtain ⟨M,m⟩ := exists_maximum G
      have b := cubic_general_matching_bound G m degree conn
      rw [hn] at b
      have ratio : 7*n≤16*M.card := by
        by_cases small : n<16
        · have e : (n+2)/18=0 := by omega
          rw [e] at b
          omega
        · omega
      exact ⟨M,m.1,m.2.1,ratio⟩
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

theorem cubic_matching_ratio {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : Family V} (m : IsMaximum G M)
    (degree : G.IsRegularOfDegree 3) : 7*Fintype.card V≤16*M.card := by
  obtain ⟨Q,hq,mq,b⟩ := matching_ratio_components_aux _ G rfl degree
  exact b.trans (Nat.mul_le_mul_left 16 (m.2.2 Q hq mq))

theorem cubic_matching_by_edge_count {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : Family V} (m : IsMaximum G M)
    (degree : G.IsRegularOfDegree 3) : 7*G.edgeFinset.card≤24*M.card := by
  have b := cubic_matching_ratio G m degree
  have e := G.sum_degrees_eq_twice_card_edges
  have d (v : V) : G.degree v=3 := degree v
  simp only [d,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at e
  omega

theorem row5106 {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : Family V} (m : IsMaximum G M)
    (h : 7*M.card≤2*G.edgeFinset.card) : ¬G.IsRegularOfDegree 3 := by
  intro degree
  have a := cubic_matching_by_edge_count G m degree
  have e := G.sum_degrees_eq_twice_card_edges
  have d (v : V) : G.degree v=3 := degree v
  simp only [d,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at e
  have n : 0<Fintype.card V := Fintype.card_pos
  omega

#print axioms cubic_matching_by_edge_count
#print axioms row5106
end MaximumMatchingAugment
