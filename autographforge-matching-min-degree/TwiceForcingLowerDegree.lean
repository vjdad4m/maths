import TripleLeafTwoForcing

namespace MaximumMatchingAugment.TwiceForcingLowerDegree
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem seed_lower {S : Finset V} {k : ℕ} (h : CographPSD.Forces G k S) :
    G.minDegree+1≤S.card+k := by
  by_contra! hsmall
  have equ : S=univ := h S Subset.rfl (by
    intro v vm few
    have d := G.minDegree_le_degree v
    have vs : (G.neighborFinset v ∩ S) ⊆ S.erase v := by
      intro w hw
      obtain ⟨wv,ws⟩ := mem_inter.mp hw
      exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp wv).ne.symm,ws⟩
    have le := card_le_card vs
    rw [card_erase_of_mem vm] at le
    have partition := card_sdiff_add_card_inter (G.neighborFinset v) S
    change _ = G.degree v at partition
    have sc := card_pos.mpr ⟨v,vm⟩
    omega)
  have size := @Fintype.card_pos V _ _
  let v : V := Classical.choice inferInstance
  have d := G.minDegree_le_degree v
  have cap := G.degree_lt_card_verts v
  rw [equ,card_univ] at hsmall
  omega

theorem forcing_lower (k : ℕ) :
    G.minDegree+1≤CographPSD.forcingNumber G k+k := by
  let P : Set ℕ := {n | ∃ S : Finset V,S.card=n ∧ CographPSD.Forces G k S}
  have ptr : (univ:Finset V).card∈P :=
    ⟨univ,rfl,fun T h _=>eq_univ_of_forall (fun v=>h (mem_univ v))⟩
  obtain ⟨S,hS,force⟩ := Nat.sInf_mem (s:=P) ⟨_,ptr⟩
  change S.card=CographPSD.forcingNumber G k at hS
  rw [←hS]
  exact seed_lower G force

theorem forcing_positive (k : ℕ) : 0<CographPSD.forcingNumber G k := by
  let P : Set ℕ := {n | ∃ S : Finset V,S.card=n ∧ CographPSD.Forces G k S}
  have ptr : (univ:Finset V).card∈P :=
    ⟨univ,rfl,fun T h _=>eq_univ_of_forall (fun v=>h (mem_univ v))⟩
  obtain ⟨S,hS,force⟩ := Nat.sInf_mem (s:=P) ⟨_,ptr⟩
  change S.card=CographPSD.forcingNumber G k at hS
  by_contra! zero
  have e : S=∅ := card_eq_zero.mp (by omega)
  have t := force ∅ (by rw [e]) (by simp [CographPSD.Stable])
  let v : V := Classical.choice inferInstance
  have hv : v∈(univ:Finset V) := mem_univ _
  rw [←t] at hv
  exact notMem_empty v hv

theorem row5240 (h : 2*G.minDegree=3*CographPSD.forcingNumber G 2) :
    ¬∀ v,Even (G.degree v) := by
  intro even
  obtain ⟨v,vmin⟩ := G.exists_minimal_degree_vertex
  obtain ⟨w,hw⟩ := even v
  rw [←vmin] at hw
  have lower := forcing_lower G 2
  have pos := forcing_positive G 2
  omega

omit [DecidableEq V] in
theorem row5241_5242 (k : ℕ) (h : G.minDegree=2*k) : ¬G.IsRegularOfDegree 3 := by
  intro cubic
  rw [cubic.minDegree_eq] at h
  omega

theorem row5243 (h : G.minDegree=CographPSD.forcingNumber G 2) :
    ¬ G.IsRegularOfDegree 3 := by
  intro c
  rw [c.minDegree_eq,CographPSD.regular_k_forcing G c.degree_eq] at h
  omega

#print axioms seed_lower
#print axioms row5240
#print axioms row5241_5242
#print axioms row5243
end MaximumMatchingAugment.TwiceForcingLowerDegree
