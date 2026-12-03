import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.Ring

open Finset Matrix SimpleGraph
open scoped BigOperators

namespace PathIncidenceProducts
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

private def d (a b : ℕ) : ℝ := if a=b then 1 else 0

/-- Sum a product of two index indicators with possibly different offsets. -/
private theorem sum_offsets (n u v a b : ℕ) :
    (∑ i : Fin n,d u (i.val+a)*d v (i.val+b)) =
      if a≤u ∧ u-a<n ∧ v=u-a+b then 1 else 0 := by
  split
  · next h =>
    let j : Fin n := ⟨u-a,h.2.1⟩
    rw [Finset.sum_eq_single j]
    · have x : u=j.val+a := by change u=u-a+a; omega
      have y : v=j.val+b := h.2.2
      simp [d,x,y]
    · intro i _ ne
      have z : u≠i.val+a := by
        intro eq
        apply ne
        apply Fin.ext
        change i.val=u-a
        omega
      simp [d,z]
    · simp
  · next h =>
    apply sum_eq_zero
    intro i _
    by_cases x : u=i.val+a
    · have y : v≠i.val+b := by
        intro eq
        have bound := i.isLt
        apply h
        omega
      simp [d,y]
    · simp [d,x]

private theorem offsets00 (n u v : ℕ) :
    (∑ i : Fin n,d u i.val*d v i.val) = if u<n ∧ v=u then 1 else 0 := by
  simpa only [Nat.add_zero,Nat.sub_zero,Nat.zero_le,true_and] using sum_offsets n u v 0 0

private theorem offsets01 (n u v : ℕ) :
    (∑ i : Fin n,d u i.val*d v (i.val+1)) = if u<n ∧ v=u+1 then 1 else 0 := by
  simpa only [Nat.add_zero,Nat.sub_zero,Nat.zero_le,true_and] using sum_offsets n u v 0 1

private theorem offsets10 (n u v : ℕ) :
    (∑ i : Fin n,d u (i.val+1)*d v i.val) = if 1≤u ∧ u-1<n ∧ v=u-1 then 1 else 0 := by
  simpa only [Nat.add_zero] using sum_offsets n u v 1 0

/-- Signed incidence of the path: edge i joins i and i+1. -/
noncomputable def B (n : ℕ) : Matrix (Fin (n+1)) (Fin n) ℝ :=
  fun v e => d v.val e.val - d v.val (e.val+1)

private theorem d_symm (v w : ℕ) : d v w=d w v := by
  simp [d,eq_comm]

private theorem product_expand (a b c d : ℝ) :
    (a-b)*(c-d)=a*c-a*d-b*c+b*d := by ring

theorem gram_apply (n : ℕ) (u v : Fin n) :
    ((B n)ᵀ * B n) u v =
      (if u=v then 2 else 0) - (if u.val+1=v.val ∨ v.val+1=u.val then 1 else 0) := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,B,product_expand,sum_add_distrib,
    sum_sub_distrib]
  simp only [d_symm _ u.val,d_symm _ v.val,d_symm _ (u.val+1),d_symm _ (v.val+1)]
  rw [offsets00,offsets00,offsets00,offsets00]
  have ltU := u.isLt
  have ltV := v.isLt
  have eq : u=v ↔ u.val=v.val := Fin.ext_iff
  simp only [eq]
  split <;> split <;> split <;> split <;> split <;> split <;> first | omega | ring

theorem lap_product_apply (n : ℕ) (u v : Fin (n+1)) :
    (B n * (B n)ᵀ) u v =
      (if u=v ∧ u.val<n then 1 else 0) + (if u=v ∧ 0<u.val then 1 else 0) -
        (if u.val+1=v.val ∨ v.val+1=u.val then 1 else 0) := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,B,product_expand,sum_add_distrib,
    sum_sub_distrib]
  rw [offsets00,offsets01,offsets10,sum_offsets]
  have ltU := u.isLt
  have ltV := v.isLt
  have eq : u=v ↔ u.val=v.val := Fin.ext_iff
  simp only [eq]
  split <;> split <;> split <;> split <;> split <;> split <;> split <;> first | omega | ring

#print axioms gram_apply
#print axioms lap_product_apply
end PathIncidenceProducts
