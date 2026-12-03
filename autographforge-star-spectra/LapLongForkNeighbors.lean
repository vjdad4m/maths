import LapForkExtensions

open SimpleGraph Finset
namespace LapComplement
set_option linter.unusedSimpArgs false

abbrev longFork := forkPlus (4:Fin 6) 5 (by decide)

theorem long_fork_adj (i j : Fin 6) :
    longFork.Adj i j ↔
      ((i.val=0 ∧ (j.val=1 ∨ j.val=2 ∨ j.val=3)) ∨
       (i.val=3 ∧ j.val=4) ∨ (i.val=4 ∧ j.val=5)) ∨
      ((j.val=0 ∧ (i.val=1 ∨ i.val=2 ∨ i.val=3)) ∨
       (j.val=3 ∧ i.val=4) ∨ (j.val=4 ∧ i.val=5)) := Iff.rfl

theorem long_fork_neighbors_zero : longFork.neighborFinset 0={1,2,3} := by
  ext i
  rw [mem_neighborFinset,long_fork_adj]
  simp only [mem_insert,mem_singleton,Fin.ext_iff]
  omega
theorem long_fork_neighbors_one : longFork.neighborFinset 1={0} := by
  ext i
  rw [mem_neighborFinset,long_fork_adj]
  simp only [mem_insert,mem_singleton,Fin.ext_iff]
  omega
theorem long_fork_neighbors_two : longFork.neighborFinset 2={0} := by
  ext i
  rw [mem_neighborFinset,long_fork_adj]
  simp only [mem_insert,mem_singleton,Fin.ext_iff]
  omega
theorem long_fork_neighbors_three : longFork.neighborFinset 3={0,4} := by
  ext i
  rw [mem_neighborFinset,long_fork_adj]
  simp only [mem_insert,mem_singleton,Fin.ext_iff]
  omega
theorem long_fork_neighbors_four : longFork.neighborFinset 4={3,5} := by
  ext i
  rw [mem_neighborFinset,long_fork_adj]
  simp only [mem_insert,mem_singleton,Fin.ext_iff]
  omega
theorem long_fork_neighbors_five : longFork.neighborFinset 5={4} := by
  ext i
  rw [mem_neighborFinset,long_fork_adj]
  simp only [mem_insert,mem_singleton,Fin.ext_iff]
  omega

#print axioms long_fork_neighbors_zero
end LapComplement
