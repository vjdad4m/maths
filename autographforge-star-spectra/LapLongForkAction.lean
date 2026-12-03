import LapLongForkNeighbors

open Matrix SimpleGraph Finset
namespace LapComplement

def longForkAction (f : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![3*f 0-f 1-f 2-f 3, f 1-f 0, f 2-f 0, 2*f 3-f 0-f 4, 2*f 4-f 3-f 5, f 5-f 4]

theorem long_fork_lap_action (f : Fin 6 → ℝ) :
    (longFork.lapMatrix ℝ).mulVec f=longForkAction f := by
  funext i
  rw [lapMatrix_mulVec_apply,←card_neighborFinset_eq_degree]
  fin_cases i
  · change ((longFork.neighborFinset 0).card:ℝ)*f 0 -
      (∑ u∈longFork.neighborFinset 0,f u) = longForkAction f 0
    rw [show longFork.neighborFinset (0:Fin 6)={1,2,3} from long_fork_neighbors_zero]
    have z1 : (1:Fin 6) ∉ ({2,3}:Finset (Fin 6)) := by decide
    have z2 : (2:Fin 6) ∉ ({3}:Finset (Fin 6)) := by decide
    simp only [card_insert_of_notMem z1,card_insert_of_notMem z2,card_singleton,sum_insert z1,sum_insert z2,sum_singleton,Nat.cast_add,Nat.cast_one]
    change (1+1+1)*f 0-(f 1+(f 2+f 3))=3*f 0-f 1-f 2-f 3
    ring
  · change ((longFork.neighborFinset 1).card:ℝ)*f 1 -
      (∑ u∈longFork.neighborFinset 1,f u) = longForkAction f 1
    rw [show longFork.neighborFinset (1:Fin 6)={0} from long_fork_neighbors_one]
    simp only [card_singleton,sum_singleton,Nat.cast_one,one_mul]
    rfl
  · change ((longFork.neighborFinset 2).card:ℝ)*f 2 -
      (∑ u∈longFork.neighborFinset 2,f u) = longForkAction f 2
    rw [show longFork.neighborFinset (2:Fin 6)={0} from long_fork_neighbors_two]
    simp only [card_singleton,sum_singleton,Nat.cast_one,one_mul]
    rfl
  · change ((longFork.neighborFinset 3).card:ℝ)*f 3 -
      (∑ u∈longFork.neighborFinset 3,f u) = longForkAction f 3
    rw [show longFork.neighborFinset (3:Fin 6)={0,4} from long_fork_neighbors_three]
    have z : (0:Fin 6) ∉ ({4}:Finset (Fin 6)) := by decide
    simp only [card_insert_of_notMem z,card_singleton,sum_insert z,sum_singleton,Nat.cast_add,Nat.cast_one]
    change (1+1)*f 3-(f 0+f 4)=2*f 3-f 0-f 4
    ring
  · change ((longFork.neighborFinset 4).card:ℝ)*f 4 -
      (∑ u∈longFork.neighborFinset 4,f u) = longForkAction f 4
    rw [show longFork.neighborFinset (4:Fin 6)={3,5} from long_fork_neighbors_four]
    have z : (3:Fin 6) ∉ ({5}:Finset (Fin 6)) := by decide
    simp only [card_insert_of_notMem z,card_singleton,sum_insert z,sum_singleton,Nat.cast_add,Nat.cast_one]
    change (1+1)*f 4-(f 3+f 5)=2*f 4-f 3-f 5
    ring
  · change ((longFork.neighborFinset 5).card:ℝ)*f 5 -
      (∑ u∈longFork.neighborFinset 5,f u) = longForkAction f 5
    rw [show longFork.neighborFinset (5:Fin 6)={4} from long_fork_neighbors_five]
    simp only [card_singleton,sum_singleton,Nat.cast_one,one_mul]
    rfl

#print axioms long_fork_lap_action
end LapComplement
