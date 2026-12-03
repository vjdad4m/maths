import DagBiSeparatedCorollaries

open Finset
open scoped BigOperators
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails

namespace DagJointDegree
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def Oriented (G : Graph n) : Prop := ∀ a b,G a b=true → G b a=true → False

def joint {V : Type} [DecidableEq V] (G : V→V→Bool) (S : Finset V) (i j : ℕ) : ℕ :=
  (S.filter (fun v=>indeg G S v=i ∧ indeg (fun a b=>G b a) S v=j)).card

theorem joint_iso {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : V→V→Bool} {H : W→W→Bool} {S : Finset V} {T : Finset W}
    (e : FIso G S H T) (i j : ℕ) : joint G S i j=joint H T i j := by
  let E : FIso (fun a b=>G b a) S (fun a b=>H b a) T :=
    ⟨e.val,fun a b=>e.property b a⟩
  exact card_filter_iso e.val _ _ (fun v=>by rw [indeg_iso e v,indeg_iso E v])

theorem card_sum_joint {G H : Graph (n+1)} (hd : SameDeck G H) (i j : ℕ) :
    (∑ p : Fin (n+1),joint G (univ.erase p) i j) =
      ∑ p : Fin (n+1),joint H (univ.erase p) i j := by
  obtain ⟨π,mate⟩ := hd
  calc
    _ = ∑ p : Fin (n+1),joint H (univ.erase (π p)) i j := by
      apply sum_congr rfl
      intro p _
      obtain ⟨σ,h⟩ := mate p
      exact joint_iso (cardIso σ h) i j
    _ = _ := Equiv.sum_comp π (fun p=>joint H (univ.erase p) i j)

def In (G : Graph n) (v : Fin n) : Finset (Fin n) :=
  univ.filter (fun w=>w≠v ∧ G w v=true)
def Out (G : Graph n) (v : Fin n) : Finset (Fin n) := In (transpose G) v

private theorem incoming_deletion (G : Graph n) (v p : Fin n) :
    indeg G (univ.erase p) v=((In G v).erase p).card := by
  unfold indeg In
  rw [filter_erase]

private theorem inout_disjoint {G : Graph n} (h : Oriented G) (v : Fin n) :
    Disjoint (In G v) (Out G v) := by
  apply disjoint_left.mpr
  intro w a b
  exact h w v (mem_filter.mp a).2.2 (mem_filter.mp b).2.2

private theorem partition_inside (G : Graph n) (v : Fin n) :
    In G v∪Out G v⊆univ.erase v := by
  apply union_subset
  · exact fun w e=>mem_erase.mpr ⟨(mem_filter.mp e).2.1,mem_univ _⟩
  · exact fun w e=>mem_erase.mpr ⟨(mem_filter.mp e).2.1,mem_univ _⟩

private theorem offdiag {V M : Type} [Fintype V] [DecidableEq V] [AddCommMonoid M]
    (f : V→V→M) : (∑ p : V,∑ v∈univ.erase p,f p v)=∑ v : V,∑ p∈univ.erase v,f p v := by
  have e (p : V) : univ.erase p=univ.filter (fun v=>v≠p) := by ext v; simp
  simp_rw [e,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro p _
  by_cases h : p=v <;> simp [h,Ne.symm]

/-- For an oriented digraph, a deleted vertex lowers at most one coordinate
of each surviving vertex's degree pair. -/
theorem deletion_transform {M : Type} [AddCommMonoid M] {G : Graph (n+1)}
    (ori : Oriented G) (f : ℕ→ℕ→M) :
    (∑ p : Fin (n+1),∑ v∈univ.erase p,
        f (indeg G (univ.erase p) v) (indeg (transpose G) (univ.erase p) v)) =
      ∑ v : Fin (n+1),
        ((n-(indeg G univ v+outdeg G v)) • f (indeg G univ v) (outdeg G v) +
        (indeg G univ v) • f (indeg G univ v-1) (outdeg G v) +
        (outdeg G v) • f (indeg G univ v) (outdeg G v-1)) := by
  classical
  rw [offdiag]
  apply sum_congr rfl
  intro v _
  let P := In G v
  let Q := Out G v
  let R := (univ.erase v)\(P∪Q)
  let a := P.card
  let b := Q.card
  let score (p : Fin (n+1)) := f (P.erase p).card (Q.erase p).card
  have split : (univ.erase v)=((P∪Q)∪R) := by
    ext p
    have ss : P∪Q⊆univ.erase v := partition_inside G v
    change p∈univ.erase v ↔ p∈(P∪Q)∪((univ.erase v)\(P∪Q))
    rw [mem_union,mem_sdiff]
    exact ⟨fun h=>by by_cases e : p∈P∪Q; exact Or.inl e; exact Or.inr ⟨h,e⟩,
      fun h=>h.elim (fun e => ss e) And.left⟩
  have disj : Disjoint P Q := inout_disjoint ori v
  have d' : Disjoint (P∪Q) R := by
    refine disjoint_left.mpr ?_
    intro p e r
    exact (mem_sdiff.mp r).2 e
  have keep : (∑ p∈univ.erase v,f (indeg G (univ.erase p) v)
        (indeg (transpose G) (univ.erase p) v))=∑ p∈univ.erase v,score p := by
    apply sum_congr rfl
    intro p _
    rw [incoming_deletion G,incoming_deletion (transpose G)]
    rfl
  have sa : (∑ p∈P,score p)=a • f (a-1) b := by
    calc
      _ = ∑ _p∈P,f (a-1) b := by
        apply sum_congr rfl
        intro p pm
        have bad : p∉Q := fun qm=>disjoint_left.mp disj pm qm
        simp [score,card_erase_of_mem pm,erase_eq_of_notMem bad,a,b]
      _ = _ := by simp [a]
  have sb : (∑ p∈Q,score p)=b • f a (b-1) := by
    calc
      _ = ∑ _p∈Q,f a (b-1) := by
        apply sum_congr rfl
        intro p qm
        have bad : p∉P := fun pm=>disjoint_left.mp disj pm qm
        simp [score,card_erase_of_mem qm,erase_eq_of_notMem bad,a,b]
      _ = _ := by simp [b]
  have sc : (∑ p∈R,score p)=(n-(a+b)) • f a b := by
    have card : R.card=n-(a+b) := by
      unfold R
      rw [card_sdiff_of_subset (partition_inside G v),card_union_of_disjoint disj,
        card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      omega
    calc
      _ = ∑ _p∈R,f a b := by
        apply sum_congr rfl
        intro p pp
        have off := (mem_sdiff.mp pp).2
        simp [score,erase_eq_of_notMem (fun h=>off (mem_union_left _ h)),
          erase_eq_of_notMem (fun h=>off (mem_union_right _ h)),a,b]
      _ = _ := by rw [sum_const,card]
  rw [keep,split,sum_union d',sum_union disj,sa,sb,sc]
  change a•f (a-1) b + b•f a (b-1) + (n-(a+b))•f a b =
    (n-(a+b))•f a b + a•f (a-1) b + b•f a (b-1)
  ac_rfl

private theorem as_sum (G : Graph n) (S : Finset (Fin n)) (i j : ℕ) :
    joint G S i j=
      ∑ v∈S, if indeg G S v=i ∧ indeg (transpose G) S v=j then (1:ℕ) else 0 := by
  exact (sum_boole (fun v=>indeg G S v=i ∧ indeg (transpose G) S v=j) S).symm

theorem recurrence {G : Graph (n+1)} (ori : Oriented G) (i j : ℕ) :
    (∑ p : Fin (n+1),joint G (univ.erase p) i j)=
      (n-(i+j))*joint G univ i j+
      (i+1)*joint G univ (i+1) j+(j+1)*joint G univ i (j+1) := by
  let F (a b : ℕ) := if a=i ∧ b=j then (1:ℕ) else 0
  have first (a b : ℕ) : (n-(a+b)) • F a b =
      (n-(i+j))*(if a=i ∧ b=j then 1 else 0) := by
    by_cases e : a=i ∧ b=j
    · simp [F,e,e.1,e.2,Nat.nsmul_eq_mul]
    · simp [F,e]
  have second (a b : ℕ) : a • F (a-1) b =
      (i+1)*(if a=i+1 ∧ b=j then 1 else 0) := by
    by_cases e : a=0
    · simp [F,e]
    · have q : a-1=i ↔ a=i+1 := by omega
      by_cases h : a=i+1 ∧ b=j
      · simp [F,q,h,h.1,h.2,Nat.nsmul_eq_mul]
      · simp [F,q,h]
  have third (a b : ℕ) : b • F a (b-1) =
      (j+1)*(if a=i ∧ b=j+1 then 1 else 0) := by
    by_cases e : b=0
    · simp [F,e]
    · have q : b-1=j ↔ b=j+1 := by omega
      by_cases h : a=i ∧ b=j+1
      · simp [F,q,h,h.1,h.2,Nat.nsmul_eq_mul]
      · simp [F,q,h]
  simp_rw [as_sum G (univ.erase _) i j]
  change (∑ p : Fin (n+1),∑ v∈univ.erase p,F (indeg G (univ.erase p) v)
      (indeg (transpose G) (univ.erase p) v))=_
  rw [deletion_transform ori F]
  simp_rw [first,second,third]
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum]
  rw [as_sum G univ i j,as_sum G univ (i+1) j,as_sum G univ i (j+1)]
  rfl

#print axioms recurrence
end DagJointDegree
