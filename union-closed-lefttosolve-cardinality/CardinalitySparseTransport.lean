import CardinalitySignedImageBudget

namespace UnionClosedBoundary
open Finset

structure LocalCreditEdge (α : Type*) where
  source : α
  target : α
  credit : ℕ
deriving DecidableEq

def outgoingCredit {α : Type*} [DecidableEq α]
    (E : Finset (LocalCreditEdge α)) (a : α) : ℤ :=
  ∑ e∈E.filter (fun e => e.source=a),(e.credit:ℤ)

def incomingCredit {α : Type*} [DecidableEq α]
    (E : Finset (LocalCreditEdge α)) (a : α) : ℤ :=
  ∑ e∈E.filter (fun e => e.target=a),(e.credit:ℤ)

/-- A sparse transport certificate covers every subfamily closed under
the listed promotions. Source deficits and target capacities are
checked separately, so no enumeration over subfamilies is needed. -/
theorem sparse_transport_budget
    {α : Type*} [DecidableEq α]
    (Y Z : Finset α) (sub : Z⊆Y) (w : α→ℤ) (E : Finset (LocalCreditEdge α))
    (row : ∀ a∈Y,signedImageDeficit (w a)≤outgoingCredit E a)
    (column : ∀ a∈Y,incomingCredit E a≤max 0 (w a))
    (closed : ∀ e∈E,e.source∈Z → e.target∈Z) :
    0≤∑ a∈Z,w a := by
  classical
  let E' := E.filter (fun e => e.source∈Z)
  have ds : (∑ a∈Z,signedImageDeficit (w a))≤∑ a∈Z,outgoingCredit E a :=
    sum_le_sum fun a ma => row a (sub ma)
  have rows :
      (∑ a∈Z,outgoingCredit E a)=∑ e∈E',(e.credit:ℤ) := by
    symm
    rw [←sum_fiberwise_of_maps_to (fun e (he : e∈E') => (mem_filter.mp he).2) (fun e : LocalCreditEdge α => (e.credit:ℤ))]
    apply sum_congr rfl
    intro a az
    unfold outgoingCredit
    have eq : E'.filter (fun e => e.source=a)=E.filter (fun e => e.source=a) := by
      ext e
      simp only [E',mem_filter]
      constructor
      · rintro ⟨⟨ee,_⟩,eq⟩
        exact ⟨ee,eq⟩
      · rintro ⟨ee,eq⟩
        exact ⟨⟨ee,eq.symm ▸ az⟩,eq⟩
    rw [eq]
  have cols :
      (∑ e∈E',(e.credit:ℤ))≤∑ a∈Z,max 0 (w a) := by
    rw [←sum_fiberwise_of_maps_to
      (fun e (he : e∈E') => closed e (mem_filter.mp he).1 (mem_filter.mp he).2)
      (fun e : LocalCreditEdge α => (e.credit:ℤ))]
    apply sum_le_sum
    intro a az
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => by omega)).trans (column a (sub az))
    intro e ee
    obtain ⟨ep,h⟩ := mem_filter.mp ee
    exact mem_filter.mpr ⟨(mem_filter.mp ep).1,h⟩
  have total := ds.trans (rows.le.trans cols)
  have eq : (∑ a∈Z,w a)=(∑ a∈Z,max 0 (w a))-(∑ a∈Z,signedImageDeficit (w a)) := by
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    unfold signedImageDeficit
    by_cases h : 0≤w a
    · rw [max_eq_right h,max_eq_left (by omega)]
      omega
    · rw [max_eq_left (by omega),max_eq_right (by omega)]
      omega
  omega

#print axioms sparse_transport_budget
end UnionClosedBoundary
