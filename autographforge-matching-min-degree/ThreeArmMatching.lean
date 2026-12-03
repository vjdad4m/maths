import PathMatchingPacking

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

structure PathArm (G : SimpleGraph V) (root : V) (n : ℕ) where
  vertex : Fin (n+1) ↪ V
  initial : vertex 0=root
  step : ∀ i j,i.val+1=j.val → G.Adj (vertex i) (vertex j)

def PathArm.tailSet {G : SimpleGraph V} {root : V} {n : ℕ} (a : PathArm G root n) : Set V :=
  fun v => ∃ i : Fin (n+1), 0 < i.val ∧ a.vertex i = v

omit [Fintype V] [DecidableEq V] in
theorem PathArm.root_not_tail {G : SimpleGraph V} {root : V} {n : ℕ} (a : PathArm G root n) :
    root∉a.tailSet := by
  rintro ⟨i,hi,h⟩
  have eq := congrArg Fin.val (a.vertex.injective (h.trans a.initial.symm))
  change i.val=0 at eq
  omega

theorem pack_arm {root : V} {n : ℕ} (A : PathArm G root n) (b : Bool) :
    ∃ M : Family V, M⊆edges G ∧ Matching M ∧ M.card=(n+b.toNat)/2 ∧
      ∀ v∈used M, v∈A.tailSet ∨ (b=true ∧ v=root) := by
  cases b
  · let succ (i : Fin n) : Fin (n+1) := ⟨i.val+1,by have := i.isLt; omega⟩
    let f : Fin n ↪ V := ⟨fun i=>A.vertex (succ i),fun i j h=>by
      have e := congrArg Fin.val (A.vertex.injective h)
      apply Fin.ext
      change i.val+1=j.val+1 at e
      omega⟩
    have e (i j : Fin n) (h : i.val+1=j.val) : G.Adj (f i) (f j) := by
      exact A.step _ _ (by change i.val+1+1=j.val+1; omega)
    obtain ⟨M,sub,mat,size,supp⟩ := pack_path G f e
    refine ⟨M,sub,mat,by simpa using size,?_⟩
    intro v hv
    obtain ⟨i,hi⟩ := supp v hv
    exact Or.inl ⟨succ i,by change 0 < i.val + 1; omega,hi⟩
  · obtain ⟨M,sub,mat,size,supp⟩ := pack_path G A.vertex A.step
    refine ⟨M,sub,mat,size,?_⟩
    intro v hv
    obtain ⟨i,hi⟩ := supp v hv
    by_cases h : i.val=0
    · have eq : i=0 := Fin.ext h
      rw [eq,A.initial] at hi
      exact Or.inr ⟨rfl,hi.symm⟩
    · exact Or.inl ⟨i,by omega,hi⟩

theorem pack_three_arms_with_flags {root : V} {a b c : ℕ}
    (A : PathArm G root a) (B : PathArm G root b) (C : PathArm G root c)
    (ab : Disjoint A.tailSet B.tailSet) (ac : Disjoint A.tailSet C.tailSet)
    (bc : Disjoint B.tailSet C.tailSet) (i j k : Bool)
    (ij : ¬(i=true ∧ j=true)) (ik : ¬(i=true ∧ k=true)) (jk : ¬(j=true ∧ k=true)) :
    ∃ M : Family V, M⊆edges G ∧ Matching M ∧
      M.card=(a+i.toNat)/2+(b+j.toNat)/2+(c+k.toNat)/2 ∧
      ∀ v∈used M, v=root ∨ v∈A.tailSet ∨ v∈B.tailSet ∨ v∈C.tailSet := by
  classical
  obtain ⟨P,p,pm,pc,ps⟩ := pack_arm G A i
  obtain ⟨Q,q,qm,qc,qs⟩ := pack_arm G B j
  obtain ⟨R,r,rm,rc,rs⟩ := pack_arm G C k
  have sep {a b : ℕ} (A : PathArm G root a) (B : PathArm G root b)
      {P Q : Family V} {i j : Bool}
      (s : ∀ v∈used P,v∈A.tailSet ∨ (i=true ∧ v=root))
      (t : ∀ v∈used Q,v∈B.tailSet ∨ (j=true ∧ v=root))
      (d : Disjoint A.tailSet B.tailSet) (f : ¬(i=true ∧ j=true)) :
      Disjoint (used P) (used Q) := by
    refine disjoint_left.mpr fun v vp vq => ?_
    rcases s v vp with h|⟨h, rfl⟩ <;> rcases t _ vq with g|⟨g,e⟩
    · exact Set.disjoint_left.mp d h g
    · exact A.root_not_tail (e ▸ h)
    · exact B.root_not_tail g
    · exact f ⟨h,g⟩
  have pq := sep A B ps qs ab ij
  have pr := sep A C ps rs ac ik
  have qr := sep B C qs rs bc jk
  have pqR : Disjoint (used (P ∪ Q)) (used R) := by
    refine disjoint_left.mpr fun v vpq vr=>?_
    obtain ⟨e,he,hv⟩ := mem_used.mp vpq
    rcases mem_union.mp he with ep|eq
    · exact disjoint_left.mp pr (mem_used.mpr ⟨e,ep,hv⟩) vr
    · exact disjoint_left.mp qr (mem_used.mpr ⟨e,eq,hv⟩) vr
  have pqu : P∪Q⊆edges G := union_subset p q
  refine ⟨P∪Q∪R,union_subset pqu r,
    matching_union_disjoint (matching_union_disjoint pm qm pq) rm pqR,?_ ,?_⟩
  · rw [matching_union_card G pqu pqR,matching_union_card G p pq,pc,qc,rc]
  · intro v hv
    obtain ⟨e,he,x⟩ := mem_used.mp hv
    rcases mem_union.mp he with h|h
    · rcases mem_union.mp h with h|h
      · exact (ps v (mem_used.mpr ⟨e,h,x⟩)).elim (fun h=>Or.inr (Or.inl h)) (fun h=>Or.inl h.2)
      · exact (qs v (mem_used.mpr ⟨e,h,x⟩)).elim (fun h=>Or.inr (Or.inr (Or.inl h))) (fun h=>Or.inl h.2)
    · exact (rs v (mem_used.mpr ⟨e,h,x⟩)).elim (fun h=>Or.inr (Or.inr (Or.inr h))) (fun h=>Or.inl h.2)

/-- A three-arm subdivided star admits a matching covering all but at
most two of its vertices. Extra edges in the ambient graph are allowed. -/
theorem pack_three_arms {root : V} {a b c : ℕ}
    (A : PathArm G root a) (B : PathArm G root b) (C : PathArm G root c)
    (ab : Disjoint A.tailSet B.tailSet) (ac : Disjoint A.tailSet C.tailSet)
    (bc : Disjoint B.tailSet C.tailSet) :
    ∃ M : Family V, M⊆edges G ∧ Matching M ∧ a+b+c≤2*M.card+1 ∧
      ∀ v∈used M, v=root ∨ v∈A.tailSet ∨ v∈B.tailSet ∨ v∈C.tailSet := by
  have emit (i j k : Bool) (ij : ¬(i=true ∧ j=true)) (ik : ¬(i=true ∧ k=true))
      (jk : ¬(j=true ∧ k=true))
      (n : a+b+c≤2*((a+i.toNat)/2+(b+j.toNat)/2+(c+k.toNat)/2)+1) :
      ∃ M : Family V, M⊆edges G ∧ Matching M ∧ a+b+c≤2*M.card+1 ∧
       ∀ v∈used M, v=root ∨ v∈A.tailSet ∨ v∈B.tailSet ∨ v∈C.tailSet := by
    obtain ⟨M,sub,mat,sz,supp⟩ := pack_three_arms_with_flags G A B C ab ac bc i j k ij ik jk
    exact ⟨M,sub,mat,sz.symm ▸ n,supp⟩
  by_cases ha : a%2=1
  · exact emit true false false (by decide) (by decide) (by decide) (by simp; omega)
  by_cases hb : b%2=1
  · exact emit false true false (by decide) (by decide) (by decide) (by simp; omega)
  · exact emit false false true (by decide) (by decide) (by decide) (by simp; omega)

#print axioms pack_three_arms
end MaximumMatchingAugment
