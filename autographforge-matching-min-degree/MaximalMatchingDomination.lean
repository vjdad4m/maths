import MaximalEdgeBudget

namespace MaximumMatchingAugment.MaximalMatchingDomination
open SimpleGraph Finset MatchingTotal

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Nonempty V] in
private theorem positive {M : Family V} (m : MaxMatching (edges G) M)
    {a b : V} (ab : G.Adj a b) : 0<M.card := by
  have E : ({a,b}:Finset V)∈edges G := (edge_iff' G _).mpr ⟨a,b,ab,rfl⟩
  obtain ⟨p,hp,_⟩ := m.2.2 _ E
  exact card_pos.mpr ⟨p,hp⟩

theorem domination_strict {M : Family V} (m : MaxMatching (edges G) M)
    (mindeg : ∀ a,2≤G.degree a) : dominationNumber G+1≤2*M.card := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨w,e⟩ := (G.degree_pos_iff_exists_adj v).mp (by have h := mindeg v; omega)
  obtain ⟨p,hp⟩ := card_pos.mp (positive G m e)
  obtain ⟨a,b,ab,rfl⟩ := (edge_iff' G _).mp (m.1 hp)
  let S := (used M).erase a
  have au : a∈used M := mem_used.mpr ⟨_,hp,by simp⟩
  have bu : b∈used M := mem_used.mpr ⟨_,hp,by simp⟩
  have dom : Dominates G S := by
    intro x
    by_cases bx : x∈S
    · exact Or.inl bx
    right
    by_cases xa : x=a
    · subst x
      exact ⟨b,mem_erase.mpr ⟨ab.ne.symm,bu⟩,ab⟩
    · have un : x∉used M := fun e=>bx (mem_erase.mpr ⟨xa,e⟩)
      have ex : ∃ y∈G.neighborFinset x,y≠a := by
        by_contra! h
        have sub : G.neighborFinset x⊆{a} := fun y hy=>mem_singleton.mpr (h y hy)
        have cap := card_le_card sub
        rw [card_neighborFinset_eq_degree,card_singleton] at cap
        have d := mindeg x
        omega
      obtain ⟨y,hy,ya⟩ := ex
      have edge := (G.mem_neighborFinset x y).mp hy
      have yu : y∈used M := by
        by_contra no
        exact (MaximalMatchingPSD.unmatched_independent G m x
          (mem_sdiff.mpr ⟨mem_univ _,un⟩) y (mem_sdiff.mpr ⟨mem_univ _,no⟩)) edge
      exact ⟨y,mem_erase.mpr ⟨ya,yu⟩,edge⟩
  have bnd : dominationNumber G≤S.card :=
    Nat.sInf_le (s:={n | ∃ D : Finset V,Dominates G D ∧ D.card=n}) ⟨S,dom,rfl⟩
  have eq : S.card=2*M.card-1 := by
    unfold S
    rw [card_erase_of_mem au,MaximalMatchingPSD.maximum_used_card G m.1 m.2.1]
  have pos := positive G m ab
  omega

theorem row5214 {M : Family V} (m : MaxMatching (edges G) M)
    (noIso : ∀ a,0<G.degree a) (bad : 2*M.card≤dominationNumber G) :
    ¬∀ a,Even (G.degree a) := by
  intro evenDeg
  have md (a : V) : 2≤G.degree a := by
    obtain ⟨w,e⟩ := evenDeg a
    have := noIso a
    omega
  have h := domination_strict G m md
  omega

theorem row5202 {M : Family V} (m : MaxMatching (edges G) M)
    {A : Finset V} (f : (∑ a∈A,G.degree a)≤G.edgeFinset.card)
    (maxA : ∀ B : Finset V,(∑ a∈B,G.degree a)≤G.edgeFinset.card → B.card≤A.card)
    (eq : 2*M.card=A.card) : ¬∃ d,G.IsRegularOfDegree d := by
  rintro ⟨d,r⟩
  have dr (a : V) : G.degree a=d := r a
  by_cases dz : d=0
  · have no : M=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨a,b,e,_⟩ := (edge_iff' G _).mp (m.1 hp)
      have p := (G.degree_pos_iff_exists_adj a).mpr ⟨b,e⟩
      rw [dr,dz] at p
      omega
    rw [no,card_empty,Nat.mul_zero] at eq
    have h := maxA univ (by simp [dr,dz])
    rw [card_univ,←eq] at h
    have ct : 0<Fintype.card V := Fintype.card_pos
    omega
  · have dp : 0<d := by omega
    obtain ⟨a⟩ := ‹Nonempty V›
    obtain ⟨b,ab⟩ := (G.degree_pos_iff_exists_adj a).mp ((dr a).symm ▸ dp)
    have mp := positive G m ab
    have low : (2*d)*M.card≤G.edgeFinset.card := by
      simp only [dr,sum_const,nsmul_eq_mul,Nat.cast_id,←eq] at f
      simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using f
    have high := MaximalEdgeBudget.edge_budget G m (fun a=>(r a).le)
    have strict := Nat.mul_lt_mul_of_pos_right (show 2*d-1<2*d by omega) mp
    exact (not_lt_of_ge low) (lt_of_le_of_lt high strict)

#print axioms domination_strict
#print axioms row5214
#print axioms row5202
end MaximumMatchingAugment.MaximalMatchingDomination
