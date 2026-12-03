import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

open Finset Matrix
namespace Quartic41
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V R : Type*} [Fintype V] [DecidableEq V] [AddCommGroup V] [Ring R]

def circulate (p : V→R) : Matrix V V R := fun i j=>p (j-i)
def convolve (p q : V→R) (d : V) : R := ∑ t,p t*q (d-t)
def delta (d : V) : R := if d=0 then 1 else 0

theorem circulate_delta : circulate (delta : V→R) = (1 : Matrix V V R) := by
  ext i j
  simp [circulate,delta,Matrix.one_apply,sub_eq_zero,eq_comm]

theorem circulate_mul (p q : V→R) :
    circulate p * circulate q=circulate (convolve p q) := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k,p (k-i)*q (j-k))=∑ t,p t*q ((j-i)-t)
  let e : V≃V :=
    ⟨fun k=>k-i,fun t=>t+i,fun k=>sub_add_cancel k i,fun t=>add_sub_cancel_right t i⟩
  have E := Equiv.sum_comp e (fun t=>p t*q ((j-i)-t))
  rw [←E]
  apply sum_congr rfl
  intro k _
  change p (k-i)*q (j-k)=p (k-i)*q ((j-i)-(k-i))
  rw [show (j-i)-(k-i)=j-k by abel]

#print axioms circulate_mul
end Quartic41
