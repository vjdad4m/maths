import CardinalityBlockFiberRank
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Fin

namespace UnionClosedBoundary
open Finset
set_option maxHeartbeats 9000000

/-- A symbolic three-block certificate. Only the singletons matter:
every pair they force is present, and all further pairs contribute
nonnegatively. This works for arbitrary block sizes and outside size
satisfying the two displayed budgets. -/
theorem blockFiber_three_bound (sizes : Fin 3 → ℕ) (positive : ∀ i, 0<sizes i)
    (r : ℕ) (H : Finset (Finset (Fin 3))) (top : (univ : Finset (Fin 3))∈H)
    (hu : ∀ A∈H,∀ B∈H,A∪B∈H)
    (singleBudget : ∀ i, (r:ℤ)+(sizes i:ℤ)+5≤3*∑ j : Fin 3,(sizes j:ℤ))
    (pairBudget : (r:ℤ)+8≤3*∑ j : Fin 3,(sizes j:ℤ)) :
    0≤∑ Q∈H,blockFiberWeight sizes r Q := by
  classical
  let w := blockFiberWeight sizes r
  let C : ℤ := ∑ j : Fin 3,(sizes j:ℤ)
  let I := (univ : Finset (Fin 3)).filter (fun i => ({i} : Finset (Fin 3))∈H)
  let one := I.image (fun i => ({i}:Finset (Fin 3)))
  let two := I.powersetCard 2
  let ends : Finset (Finset (Fin 3)) := {∅,univ}
  let B := (ends∪one)∪two
  have emptyW : w ∅ = -3*((r:ℤ)+1) := by
    rw [show w ∅ = blockFiberWeight sizes r ∅ by rfl,blockFiberWeight_rank]
    simp
    omega
  have topW : w univ = 3*((r:ℤ)+C) := by
    rw [show w univ = blockFiberWeight sizes r univ by rfl,blockFiberWeight_rank]
    simp [C,Nat.cast_sum,Fintype.card_fin]
  have singW (i : Fin 3) : w {i} = -((r:ℤ)+(sizes i:ℤ))-2 := by
    rw [show w {i}=blockFiberWeight sizes r {i} by rfl,blockFiberWeight_rank]
    simp [Nat.cast_add]
  have pairW (Q : Finset (Fin 3)) (q : Q.card=2) :
      w Q=(r:ℤ)+∑ i∈Q,(sizes i:ℤ)-1 := by
    rw [show w Q=blockFiberWeight sizes r Q by rfl,blockFiberWeight_rank]
    simp [q,Nat.cast_sum]
  have pairPos (Q : Finset (Fin 3)) (q : Q.card=2) : 0≤w Q := by
    rw [pairW Q q]
    have ge : (∑ _∈Q,(1:ℤ))≤∑ i∈Q,(sizes i:ℤ) := by
      apply sum_le_sum
      intro i _
      exact_mod_cast positive i
    simp [q] at ge
    omega
  have d01 : Disjoint ends one := by
    apply Finset.disjoint_left.mpr
    intro Q qE q1
    obtain ⟨i,_,ie⟩ := mem_image.mp q1
    have nc : Q.card=1 := ie ▸ card_singleton i
    change Q∈({∅,univ}:Finset (Finset (Fin 3))) at qE
    rcases mem_insert.mp qE with rfl|qE
    · simp at nc
    · obtain rfl : Q=univ := mem_singleton.mp qE
      simp at nc
  have d2 : Disjoint (ends∪one) two := by
    apply Finset.disjoint_left.mpr
    intro Q q q2
    have cr := (mem_powersetCard.mp q2).2
    rcases mem_union.mp q with q|q
    · change Q∈({∅,univ}:Finset (Finset (Fin 3))) at q
      rcases mem_insert.mp q with rfl|q
      · simp at cr
      · obtain rfl : Q=univ := mem_singleton.mp q
        simp at cr
    · obtain ⟨i,_,rfl⟩ := mem_image.mp q
      simp at cr
  have inc : B⊆insert ∅ H := by
    intro Q h
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with q|q
      · change Q∈({∅,univ}:Finset (Finset (Fin 3))) at q
        rcases mem_insert.mp q with rfl|q
        · exact mem_insert_self .. 
        · exact mem_insert_of_mem ((mem_singleton.mp q).symm ▸ top)
      · obtain ⟨i,ii,rfl⟩ := mem_image.mp q
        exact mem_insert_of_mem (mem_filter.mp ii).2
    · obtain ⟨sub,ct⟩ := mem_powersetCard.mp h
      obtain ⟨i,j,_,eq⟩ := card_eq_two.mp ct
      have iI : i∈I := sub (eq.symm ▸ (by simp : i∈({i,j}:Finset (Fin 3))))
      have jI : j∈I := sub (eq.symm ▸ (by simp : j∈({i,j}:Finset (Fin 3))))
      have eqUnion : ({i}:Finset (Fin 3))∪{j}=Q := by
        rw [eq]
        ext x
        simp
      exact mem_insert_of_mem (eqUnion ▸ hu _ (mem_filter.mp iI).2 _ (mem_filter.mp jI).2)
  have other : 0≤∑ Q∈(insert ∅ H)\B,w Q := by
    apply sum_nonneg
    intro Q q
    obtain ⟨mem,n⟩ := mem_sdiff.mp q
    have nonzero : Q.card≠0 := fun e => n (card_eq_zero.mp e ▸
      mem_union_left _ (mem_union_left _ (mem_insert_self ..)))
    have nottop : Q.card≠3 := by
      intro e
      have u : Q=univ := eq_of_subset_of_card_le (subset_univ Q) (by simp [e])
      exact n (u ▸ mem_union_left _ (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))))
    have notone : Q.card≠1 := by
      intro e
      obtain ⟨i,rfl⟩ := card_eq_one.mp e
      have h : ({i}:Finset (Fin 3))∈H := (mem_insert.mp mem).resolve_left (by simp)
      have im : i∈I := mem_filter.mpr ⟨mem_univ _,h⟩
      exact n (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ im)))
    have cap : Q.card≤3 := by simpa using card_le_univ Q
    exact pairPos Q (by omega)
  have sumEnds : (∑ Q∈ends,w Q)=3*C-3 := by
    change (∑ Q∈({∅,univ}:Finset (Finset (Fin 3))),w Q)=_
    rw [sum_insert (by decide : (∅ : Finset (Fin 3))∉({univ}:Finset (Finset (Fin 3)))),sum_singleton,emptyW,topW]
    omega
  have sumOne : (∑ Q∈one,w Q)=
      ∑ i∈I,(-((r:ℤ)+(sizes i:ℤ))-2) := by
    rw [show one=I.image (fun i=>({i}:Finset (Fin 3))) by rfl,
      sum_image (fun i _ j _ eq => singleton_inj.mp eq)]
    exact sum_congr rfl (fun i _ => singW i)
  have cI : I.card≤3 := by simpa using card_le_univ I
  have budget3 : (3:ℤ)≤C := by
    have ge : (∑ i : Fin 3,(1:ℤ))≤∑ i : Fin 3,(sizes i:ℤ) := by
      apply sum_le_sum
      intro i _
      exact_mod_cast positive i
    simpa [C] using ge
  have low : 0≤∑ Q∈B,w Q := by
    change 0≤∑ Q∈((ends∪one)∪two),w Q
    rw [sum_union d2,sum_union d01,sumEnds,sumOne]
    rcases (show I.card=0∨I.card=1∨I.card=2∨I.card=3 by omega) with z|u|p|t
    · have eq := card_eq_zero.mp z
      have p2 : two=∅ := powersetCard_eq_empty.mpr (by omega)
      rw [eq,p2,sum_empty,sum_empty]
      omega
    · obtain ⟨i,eq⟩ := card_eq_one.mp u
      have p2 : two=∅ := powersetCard_eq_empty.mpr (by omega)
      rw [eq,p2,sum_empty,sum_singleton]
      have b := singleBudget i
      change (r:ℤ)+(sizes i:ℤ)+5≤3*C at b
      omega
    · have eq : two={I} := by
        change I.powersetCard 2={I}
        rw [←p,powersetCard_self]
      obtain ⟨i,j,ne,h⟩ := card_eq_two.mp p
      rw [eq,sum_singleton,pairW I p,h,
        sum_insert (by simpa using ne),sum_singleton,
        sum_insert (by simpa using ne),sum_singleton]
      change (r:ℤ)+8≤3*C at pairBudget
      omega
    · have eq : I=univ := eq_of_subset_of_card_le (subset_univ I) (by simp [t])
      have data : (univ : Finset (Fin 3)).powersetCard 2 =
          ({{0,1},{0,2},{1,2}} : Finset (Finset (Fin 3))) := by decide +kernel
      have eq2 : two=({{0,1},{0,2},{1,2}} : Finset (Finset (Fin 3))) := by
        change I.powersetCard 2=_
        rw [eq,data]
      rw [eq,eq2,sum_insert (by decide),sum_insert (by decide),sum_singleton,
        pairW {0,1} (by decide),pairW {0,2} (by decide),pairW {1,2} (by decide)]
      simp [C,Fin.sum_univ_three] at budget3 ⊢
      omega
  have support := sum_sdiff (f:=w) inc
  have big : 0≤∑ Q∈insert ∅ H,w Q := by omega
  change 0≤∑ Q∈H,w Q
  by_cases e : (∅ : Finset (Fin 3))∈H
  · rwa [insert_eq_of_mem e] at big
  · rw [sum_insert e,emptyW] at big
    omega

#print axioms blockFiber_three_bound
end UnionClosedBoundary
