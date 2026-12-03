import ExactClawTree
import CycleMeanDistance
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

namespace ExactPathMean
open Finset SimpleGraph CompleteCycle ClawFreeTree
open private walk_moves from PathRadius
open private path_dist_ordered from ExactClawTree
open scoped BigOperators
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

private def D (i j : ℕ) : ℤ := ((i-j : ℕ):ℤ)+((j-i : ℕ):ℤ)

private theorem distance_exact {n : ℕ} (i j : Fin n) :
    ((pathGraph n).dist i j : ℤ)=D i.val j.val := by
  by_cases e : i.val≤j.val
  · have u := path_dist_ordered i j e
    obtain ⟨w,s⟩ := (pathGraph_preconnected n i j).exists_walk_length_eq_dist
    have z := walk_moves w
    rw [s] at z
    have q : (pathGraph n).dist i j=j.val-i.val := by omega
    rw [q]
    simp [D,Nat.sub_eq_zero_of_le e]
  · have u := path_dist_ordered j i (by omega)
    obtain ⟨w,s⟩ := (pathGraph_preconnected n j i).exists_walk_length_eq_dist
    have z := walk_moves w
    rw [s] at z
    have q : (pathGraph n).dist j i=i.val-j.val := by omega
    rw [SimpleGraph.dist_comm,q]
    have le : j.val ≤ i.val := by omega
    rw [D,Nat.sub_eq_zero_of_le le]
    simp

private def tail (n : ℕ) : ℤ := ∑ i : Fin n,((n:ℤ)-(i.val:ℤ))

private theorem twice_tail (n : ℕ) : 2*tail n=(n:ℤ)*(n+1) := by
  induction n with
  | zero => simp [tail]
  | succ n ih =>
    have e : tail (n+1)=tail n+n+1 := by
      unfold tail
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last,Nat.cast_add,Nat.cast_one]
      have f (i : Fin n) : (n:ℤ)+1-i.val=((n:ℤ)-i.val)+1 := by ring
      simp_rw [f,sum_add_distrib]
      simp
    rw [e]
    calc
      2 * (tail n + ↑n + 1) = 2*tail n+2*n+2 := by ring
      _ = ((n+1:ℕ):ℤ)*(((n+1:ℕ):ℤ)+1) := by rw [ih]; push_cast; ring

private def total (n : ℕ) : ℤ := ∑ i : Fin n,∑ j : Fin n,D i.val j.val

private theorem recurrence (n : ℕ) : total (n+1)=total n+2*tail n := by
  have a (i : Fin n) : D i.val n=(n:ℤ)-i.val := by
    have le := Nat.le_of_lt i.isLt
    unfold D
    rw [Nat.sub_eq_zero_of_le le,Nat.cast_sub le]
    simp
  have b (i : Fin n) : D n i.val=(n:ℤ)-i.val := by
    have le := Nat.le_of_lt i.isLt
    unfold D
    rw [Nat.sub_eq_zero_of_le le,Nat.cast_sub le]
    simp
  have row (i : Fin n) : (∑ j : Fin (n+1),D i.val j.val)=
      (∑ j : Fin n,D i.val j.val)+((n:ℤ)-i.val) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,a]
  have last : (∑ j : Fin (n+1),D n j.val)=tail n := by
    rw [Fin.sum_univ_castSucc]
    simp [tail,b,D]
  unfold total
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last,row,last,sum_add_distrib]
  change total n+tail n+tail n=total n+2*tail n
  ring

private theorem total_closed (n : ℕ) : 3*total n=(n:ℤ)*((n:ℤ)-1)*((n:ℤ)+1) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [recurrence]
    calc
      3 * (total n + 2 * tail n) = 3*total n+3*(2*tail n) := by ring
      _ = ((n+1:ℕ):ℤ)*(((n+1:ℕ):ℤ)-1)*(((n+1:ℕ):ℤ)+1) := by
        rw [ih,twice_tail]
        push_cast
        ring

theorem mean_path (n : ℕ) (hn : 2≤n) :
    meanDistance (pathGraph n)=((n:ℚ)+1)/3 := by
  have H : (∑ i : Fin n,∑ j : Fin n,((pathGraph n).dist i j : ℤ))=total n := by
    simp only [distance_exact,total]
  have K := total_closed n
  rw [←H] at K
  let s : ℕ := ∑ i : Fin n,∑ j : Fin n,(pathGraph n).dist i j
  have e : 3*(s:ℤ)=(n:ℤ)*((n:ℤ)-1)*((n:ℤ)+1) := by simpa [s] using K
  have q : 3*(s:ℚ)=(n:ℚ)*((n:ℚ)-1)*((n:ℚ)+1) := by exact_mod_cast e
  unfold meanDistance
  rw [Fintype.card_fin]
  change (s:ℚ)/(↑(n*(n-1)) : ℚ)=((n:ℚ)+1)/3
  push_cast [Nat.cast_sub (show 1≤n by omega)]
  have a : (n:ℚ)≠0 := by exact_mod_cast (by omega : n≠0)
  have b : (n:ℚ)-1≠0 := by
    intro h
    have c : (n:ℚ)=1 := by linarith
    exact (by omega : n≠1) (by exact_mod_cast c)
  field_simp [a,b]
  exact (mul_comm (s:ℚ) 3).trans q

theorem row1615 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2≤Fintype.card V)
    (tree : G.IsTree) (claw : ClawFreeTree.ClawFree G) :
    meanDistance G=((Fintype.card V:ℚ)+1)/3 := by
  obtain ⟨n,len,⟨F⟩⟩ := claw_free_tree_path G tree claw
  rw [←meanDistance_iso F,mean_path _ (by omega),len]

#print axioms mean_path
#print axioms row1615
end ExactPathMean
