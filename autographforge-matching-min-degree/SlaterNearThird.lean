import MaximalMatchingSlater

namespace SlaterNearThird
open SimpleGraph Finset
open MaximumMatchingAugment.MaximalMatchingSlater (slater)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem slater_small (co : G.Connected) {a : V} (ha : 3≤G.degree a) :
    slater G≤(Fintype.card V+1)/3 := by
  classical
  let n := Fintype.card V
  let k := (n+1)/3
  have hn : 3≤n := ha.trans (by
    rw [←card_neighborFinset_eq_degree]; exact card_le_univ _)
  have kpos : 1≤k := by dsimp [k]; omega
  have kcap : k≤n := by dsimp [k]; omega
  let T := (univ : Finset V).filter fun x=>2≤G.degree x
  have am : a∈T := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have witness : ∃ S : Finset V,S.card=k ∧ n≤k+∑ v∈S,G.degree v := by
    by_cases large : k≤T.card
    · obtain ⟨S,asub,sub,sz⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr am)
        (by simpa using kpos) large
      refine ⟨S,sz,?_⟩
      have as : a∈S := asub (mem_singleton_self _)
      have each : ∑ _v∈S.erase a,(2:ℕ)≤∑ v∈S.erase a,G.degree v :=
        sum_le_sum (fun v hv=>(mem_filter.mp (sub (mem_of_mem_erase hv))).2)
      have eq := sum_erase_add (s:=S) (f:=fun v=>G.degree v) as
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem as,sz] at each
      dsimp [k] at *
      omega
    · obtain ⟨S,sub,_,sz⟩ := exists_subsuperset_card_eq (subset_univ T) (by omega : T.card≤k)
        (by simpa [n] using kcap)
      refine ⟨S,sz,?_⟩
      have rest : ∑ v∈Sᶜ,G.degree v≤∑ _v∈Sᶜ,(1:ℕ) := by
        apply sum_le_sum
        intro v hv
        have h : ¬2≤G.degree v := fun q=>mem_compl.mp hv (sub (mem_filter.mpr ⟨mem_univ _,q⟩))
        omega
      simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_compl,sz] at rest
      have tot := sum_compl_add_sum S (fun v=>G.degree v)
      have restBound : (∑ v∈(Sᶜ : Finset V),G.degree v)≤n-k := rest
      rw [G.sum_degrees_eq_twice_card_edges] at tot
      have edge := co.card_vert_le_card_edgeSet_add_one
      rw [Nat.card_eq_fintype_card (α:=V),Nat.card_eq_fintype_card (α:=G.edgeSet),←edgeFinset_card] at edge
      change n≤_ at edge
      omega
  exact Nat.sInf_le (s:={t | ∃ S : Finset V,S.card=t ∧ n≤t+∑ v∈S,G.degree v}) witness

theorem degree_two (co : G.Connected) (h : Fintype.card V+2≤3*slater G) :
    ∀ a,G.degree a≤2 := by
  intro a
  by_contra! q
  have b := slater_small G co q
  omega

theorem row5316 (co : G.Connected) (h : Fintype.card V+2≤3*slater G) :
    (∀ a,G.degree a≤3) ∧ G.CliqueFree 4 := by
  have cap := degree_two G co h
  refine ⟨fun a=>(cap a).trans (by decide),?_⟩
  intro K c
  obtain ⟨a,ma⟩ := card_pos.mp (by rw [c.card_eq]; decide : 0<K.card)
  have sub : K.erase a⊆G.neighborFinset a := by
    intro b hb
    exact (G.mem_neighborFinset _ _).mpr (c.isClique ma (mem_of_mem_erase hb)
      (ne_of_mem_erase hb).symm)
  have low := card_le_card sub
  rw [card_erase_of_mem ma,c.card_eq,card_neighborFinset_eq_degree] at low
  have b := cap a
  omega

#print axioms row5316
end SlaterNearThird
