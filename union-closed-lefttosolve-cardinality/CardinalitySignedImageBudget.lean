import CardinalityLocalModuleRelabel
import Mathlib.Algebra.Order.Ring.Int

namespace UnionClosedBoundary
open Finset

def signedImageDeficit (v : ℤ) : ℤ := max 0 (-v)

/-- A bound on a map's multiplicities gives a sum estimate even for
signed weights. Only the negative outputs need a correction. -/
theorem signed_image_budget
    {α β : Type*} [DecidableEq β]
    (A : Finset α) (f : α→β) (w : β→ℤ) (m : ℕ) (_mPos : 1≤m)
    (cap : ∀ B∈A.image f,(A.filter (fun a => f a=B)).card≤m) :
    (∑ a∈A,w (f a))≤
      (m:ℤ)*(∑ B∈A.image f,w B)+
      ((m:ℤ)-1)*(∑ B∈A.image f,signedImageDeficit (w B)) := by
  classical
  let R := A.image f
  have count :
      (∑ a∈A,w (f a))=
        ∑ B∈R,((A.filter (fun a => f a=B)).card:ℤ)*w B := by
    calc
      _ = ∑ B∈R,∑ a∈A.filter (fun a => f a=B),w (f a) := by
        symm
        exact sum_fiberwise_of_maps_to (fun a h => mem_image_of_mem f h) _
      _ = _ := by
        apply sum_congr rfl
        intro B b
        have e :
            (∑ a∈A.filter (fun a => f a=B),w (f a))=
              ∑ _∈A.filter (fun a => f a=B),w B := by
          apply sum_congr rfl
          intro a h
          rw [(mem_filter.mp h).2]
        rw [e,sum_const,nsmul_eq_mul]
  rw [count,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro B b
  let c := (A.filter (fun a => f a=B)).card
  have hN : 1≤c := by
    obtain ⟨a,h,e⟩ := mem_image.mp b
    exact card_pos.mpr ⟨a,mem_filter.mpr ⟨h,e⟩⟩
  have hC := cap B b
  change c≤m at hC
  change (c:ℤ)*w B≤(m:ℤ)*w B+((m:ℤ)-1)*signedImageDeficit (w B)
  by_cases pos : 0≤w B
  · have d : signedImageDeficit (w B)=0 := max_eq_left (by omega)
    rw [d,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hC) pos
  · have d : signedImageDeficit (w B)= -w B := max_eq_right (by omega)
    rw [d,show (m:ℤ)*w B+((m:ℤ)-1)*(-w B)=w B by ring]
    have h := mul_le_mul_of_nonpos_right (show (1:ℤ)≤(c:ℤ) by omega) (le_of_not_ge pos)
    rwa [one_mul] at h

/-- Joining a fixed module member can identify at most (2^b) gate
traces, where (b) is the number of its gate points. -/
theorem union_gate_trace_fiber_card
    {V : Type*} [DecidableEq V]
    (J : Finset (Finset V)) (G M B : Finset V) (small : ∀ A∈J,A⊆G) :
    ((J.filter (fun A => A∪M=B)).card)≤2^(M∩G).card := by
  classical
  let S := J.filter (fun A => A∪M=B)
  let K := M∩G
  let f (A : Finset V) := A∩K
  have fits : ∀ A∈S, f A∈K.powerset := by
    intro A a
    exact mem_powerset.mpr inter_subset_right
  have inj : Set.InjOn f (↑S : Set (Finset V)) := by
    intro A a C c eq
    obtain ⟨aJ,ae⟩ := mem_filter.mp a
    obtain ⟨cJ,ce⟩ := mem_filter.mp c
    change A∩K=C∩K at eq
    have m : A∪M=C∪M := ae.trans ce.symm
    ext x
    by_cases xM : x∈M
    · constructor
      · intro xA
        have xK : x∈K := mem_inter.mpr ⟨xM,small A aJ xA⟩
        exact (mem_inter.mp (eq ▸ mem_inter.mpr ⟨xA,xK⟩)).1
      · intro xC
        have xK : x∈K := mem_inter.mpr ⟨xM,small C cJ xC⟩
        exact (mem_inter.mp (eq.symm ▸ mem_inter.mpr ⟨xC,xK⟩)).1
    · have e : x∈A∪M ↔ x∈C∪M := by rw [m]
      simpa [xM] using e
  have h := card_le_card_of_injOn f fits inj
  rw [card_powerset] at h
  exact h

#print axioms signed_image_budget
#print axioms union_gate_trace_fiber_card
end UnionClosedBoundary
