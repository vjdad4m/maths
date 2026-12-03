import MaximumMatchingAugment

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Consecutive pairs of an injectively embedded path form a matching.
The path need not be induced. -/
theorem pack_path {n : ℕ} (f : Fin n ↪ V)
    (adj : ∀ i j, i.val+1=j.val → G.Adj (f i) (f j)) :
    ∃ M : Family V, M⊆edges G ∧ Matching M ∧ M.card=n/2 ∧
      ∀ v∈used M, v∈Set.range f := by
  let l (i : Fin (n/2)) : Fin n := ⟨2*i.val,by have := i.isLt; omega⟩
  let r (i : Fin (n/2)) : Fin n := ⟨2*i.val+1,by have := i.isLt; omega⟩
  let p (i : Fin (n/2)) : Finset V := {f (l i),f (r i)}
  have ix {i j : Fin (n/2)} {v : V} (hi : v∈p i) (hj : v∈p j) : i=j := by
    have e (k : Fin (n/2)) (h : v∈p k) :
        v=f (l k) ∨ v=f (r k) := by simpa [p] using h
    rcases e i hi with a|a <;> rcases e j hj with b|b
    all_goals
      have z := congrArg Fin.val (f.injective (a.symm.trans b))
      apply Fin.ext
      dsimp [l,r] at z
      omega
  have pinj : Function.Injective p := by
    intro i j h
    have u : f (l i)∈p i := by simp [p]
    exact ix u (h ▸ u)
  let M := (univ : Finset (Fin (n/2))).map ⟨p,pinj⟩
  have ms : M⊆edges G := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_map.mp hq
    exact (edge_iff' G _).mpr ⟨f (l i),f (r i),adj _ _ rfl,rfl⟩
  have mat : Matching M := by
    intro q hq w hw ne
    obtain ⟨i,_,rfl⟩ := mem_map.mp hq
    obtain ⟨j,_,rfl⟩ := mem_map.mp hw
    exact disjoint_left.mpr fun _ hi hj=>ne (congrArg p (ix hi hj))
  refine ⟨M,ms,mat,by simp [M],?_⟩
  intro v hv
  obtain ⟨q,hq,hvq⟩ := mem_used.mp hv
  obtain ⟨i,_,rfl⟩ := mem_map.mp hq
  rcases (show v=f (l i) ∨ v=f (r i) by simpa [p] using hvq) with a|a
  · exact ⟨l i,a.symm⟩
  · exact ⟨r i,a.symm⟩

theorem matching_union_disjoint {P Q : Family V} (p : Matching P) (q : Matching Q)
    (d : Disjoint (used P) (used Q)) : Matching (P∪Q) := by
  intro a ha b hb ne
  rcases mem_union.mp ha with pa|qa <;> rcases mem_union.mp hb with pb|qb
  · exact p _ pa _ pb ne
  · exact disjoint_left.mpr fun v va vb =>
      disjoint_left.mp d (mem_used.mpr ⟨a,pa,va⟩) (mem_used.mpr ⟨b,qb,vb⟩)
  · exact disjoint_left.mpr fun v va vb =>
      disjoint_left.mp d (mem_used.mpr ⟨b,pb,vb⟩) (mem_used.mpr ⟨a,qa,va⟩)
  · exact q _ qa _ qb ne

theorem matching_union_card {P Q : Family V} (p : P⊆edges G)
    (d : Disjoint (used P) (used Q)) : (P∪Q).card=P.card+Q.card := by
  apply card_union_of_disjoint
  refine disjoint_left.mpr fun e ep eq => ?_
  obtain ⟨a,b,_,rfl⟩ := (edge_iff' G _).mp (p ep)
  exact disjoint_left.mp d
    (mem_used.mpr ⟨_,ep,mem_insert_self _ _⟩) (mem_used.mpr ⟨_,eq,mem_insert_self _ _⟩)

#print axioms pack_path
#print axioms matching_union_disjoint
#print axioms matching_union_card
end MaximumMatchingAugment
