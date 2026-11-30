import CardinalitySmall
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem sum_mod_two {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ i∈s, f i) % 2 = (∑ i∈s, f i % 2) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a S h ih =>
    rw [sum_insert h,sum_insert h,Nat.add_mod (f a),ih,Nat.add_mod (f a%2)]
    simp

private theorem parity_filter_card {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.filter (fun a => f a%2=1)).card % 2 = (∑ i∈s, f i) % 2 := by
  classical
  rw [sum_mod_two]
  have q : (s.filter (fun a => f a%2=1)).card = ∑ i∈s, f i%2 := by
    rw [card_eq_sum_ones,sum_filter]
    apply sum_congr rfl
    intro i _
    have h : f i % 2 < 2 := Nat.mod_lt _ (by decide)
    split <;> omega
  rw [q]

private def paritySupport (U : Finset V) (H : Finset (Finset V)) : Finset V :=
  U.filter fun i => ((H.filter fun B => i∈B).card % 2 = 1)

private theorem inter_paritySupport (U : Finset V) (F H : Finset (Finset V))
    (hH : H⊆F) (A : Finset V) (aF : A∈F) (aU : A⊆U)
    (aOdd : A.card % 2 = 1)
    (evenInter : ∀ X∈F, ∀ Y∈F, X≠Y → (X∩Y).card%2=0) :
    (A∩paritySupport U H).card % 2 = if A∈H then 1 else 0 := by
  classical
  have cut : A∩paritySupport U H = A.filter (fun i => (H.filter fun B => i∈B).card%2=1) := by
    ext i
    simp only [paritySupport,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,aU h.1,h.2⟩⟩
  rw [cut,parity_filter_card]
  have count : (∑ i∈A, (H.filter fun B => i∈B).card) = ∑ B∈H, (A∩B).card := by
    simp only [card_eq_sum_ones,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun B _ => ?_
    rw [← sum_filter]
    congr 1
  rw [count,sum_mod_two]
  have step : (∑ B∈H, (A∩B).card%2) = ∑ B∈H, (if B=A then 1 else 0) := by
    apply sum_congr rfl
    intro B bH
    by_cases eq : B=A
    · subst B
      simp [aOdd]
    · rw [if_neg eq,evenInter A aF B (hH bH) (Ne.symm eq)]
  rw [step,sum_ite_eq']
  split <;> rfl

/-- Elementary parity bound (the odd-town argument) for a set family with
odd individual sizes and even pairwise intersection sizes. -/
theorem card_of_odd_even_intersections_le (U : Finset V) (F : Finset (Finset V))
    (sub : ∀ A∈F, A⊆U) (odd : ∀ A∈F, A.card%2=1)
    (evenInter : ∀ A∈F, ∀ B∈F, A≠B → (A∩B).card%2=0) :
    F.card ≤ U.card := by
  classical
  have inc : (F.powerset.image (paritySupport U)) ⊆ U.powerset := by
    intro H hh
    obtain ⟨A,_,rfl⟩ := mem_image.mp hh
    exact mem_powerset.mpr (filter_subset _ _)
  have inj : Set.InjOn (paritySupport U) (↑F.powerset : Set (Finset (Finset V))) := by
    intro A aF B bF eq
    have ha := mem_powerset.mp (mem_coe.mp aF)
    have hb := mem_powerset.mp (mem_coe.mp bF)
    ext C
    by_cases cF : C∈F
    · have iA := inter_paritySupport U F A ha C cF (sub C cF) (odd C cF) evenInter
      have iB := inter_paritySupport U F B hb C cF (sub C cF) (odd C cF) evenInter
      rw [eq,iB] at iA
      by_cases a : C∈A <;> by_cases b : C∈B <;> simp_all
    · exact ⟨fun h => False.elim (cF (ha h)),fun h => False.elim (cF (hb h))⟩
  have cc := card_le_card inc
  rw [card_image_of_injOn inj,card_powerset,card_powerset] at cc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp cc

#print axioms card_of_odd_even_intersections_le
end UnionClosedBoundary
