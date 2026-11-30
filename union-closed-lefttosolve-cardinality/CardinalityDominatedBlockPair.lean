import CardinalityPairFiberCapacity

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- A tied block can replace the third point in the dominated-triple
argument without a bound on the ground-set size. -/
theorem cardinalityWeighted_dominated_block_pair
    (F : Finset (Finset V)) (C : Finset V) (x y : V)
    (xy : x≠y) (cx : x∉C) (cy : y∉C) (cn : C.Nonempty)
    (top : C∪{x,y}∈F) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (tied : ∀ A∈F,A∩C=∅ ∨ C⊆A)
    (guard : ∀ A∈F,(A∩C).Nonempty → x∈A ∨ y∈A) :
    ∃ w∈({x,y}:Finset V), (∑ A∈F.filter (fun A => w∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => w∈A), A.card := by
  classical
  let K := C∪{x,y}
  let P : Finset (Finset V) := {{x},{y},C∪{x},C∪{y}}
  have dx : x∈K := by simp [K]
  have dy : y∈K := by simp [K]
  have d : Disjoint C ({x,y}:Finset V) := Finset.disjoint_left.mpr (by
    intro v vc vp
    simp only [mem_insert,mem_singleton] at vp
    rcases vp with rfl|rfl
    · exact cx vc
    · exact cy vc)
  have size : K.card=C.card+2 := by
    unfold K
    rw [card_union_of_disjoint d]
    simp [xy]
  have capP : P.card≤2*(K.card-1) := by
    have p4 : P.card≤4 := by
      change (insert _ (insert _ (insert _ {_} : Finset (Finset V)))).card≤4
      grw [card_insert_le,card_insert_le,card_insert_le]
      simp
    have cp := card_pos.mpr cn
    omega
  have gK (A : Finset V) (af : A∈F) (hit : (A∩K).Nonempty) : x∈A ∨ y∈A := by
    obtain ⟨z,zh⟩ := hit
    obtain ⟨za,zk⟩ := mem_inter.mp zh
    rcases mem_union.mp zk with c|p
    · exact guard A af ⟨z,mem_inter.mpr ⟨za,c⟩⟩
    · simp only [mem_insert,mem_singleton] at p
      rcases p with rfl|rfl
      · exact Or.inl za
      · exact Or.inr za
  have mK (A : Finset V) (af : A∈F) (mixed : (x∈A ∧ y∉A) ∨ (y∈A ∧ x∉A)) :
      A∩K∈P := by
    have decomp : A∩K=(A∩C)∪(A∩{x,y}) := by
      ext v
      simp only [K,mem_inter,mem_union]
      tauto
    have small (a b : V) (aa : a∈A) (bn : b∉A) :
        A∩({a,b}:Finset V)={a} := by
      ext z
      simp only [mem_inter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨az,rfl|rfl⟩
        · rfl
        · exact (bn az).elim
      · rintro rfl
        exact ⟨aa,Or.inl rfl⟩
    rcases mixed with ⟨ax,ny⟩|⟨ay,nx⟩
    · rw [decomp,small x y ax ny]
      rcases tied A af with z|full
      · simp [z,P]
      · simp [inter_eq_right.mpr full,P]
    · have pair : ({x,y}:Finset V)={y,x} := by
        ext v
        simp only [mem_insert,mem_singleton]
        tauto
      rw [decomp,pair,small y x ay nx]
      rcases tied A af with z|full
      · simp [z,P]
      · simp [inter_eq_right.mpr full,P]
  have h := score_pair_of_trace_capacity F K x y xy dx dy top hu gK P mK capP
  by_cases nx : 0≤score F x
  · exact ⟨x,by simp,(score_nonneg_iff F x).mp nx⟩
  · exact ⟨y,by simp,(score_nonneg_iff F y).mp (by omega)⟩

#print axioms cardinalityWeighted_dominated_block_pair
end UnionClosedBoundary
