import TriangleFreeTriameter
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace MaximumMatchingAugment
open SimpleGraph Finset
set_option linter.unusedSimpArgs false

variable {V : Type*} (G : SimpleGraph V)

private theorem walk_parity (c : V→Fin 2) (color : ∀ {i j},G.Adj i j → c i≠c j)
    {i j : V} (p : G.Walk i j) : ((c i).val+p.length)%2=(c j).val := by
  induction p with
  | nil =>
    simp only [Walk.length_nil,Nat.add_zero,Nat.mod_eq_of_lt (Fin.isLt _)]
  | @cons i w j edge p ih =>
    have ne : (c i).val ≠ (c w).val := fun e => color edge (Fin.ext e)
    have ci := (c i).isLt
    have cw := (c w).isLt
    have cj := (c j).isLt
    rw [Walk.length_cons]
    omega

theorem bipartite_triple_distance_even (conn : G.Connected) (bip : G.IsBipartite)
    (x y z : V) : (G.dist x y+G.dist y z+G.dist x z)%2=0 := by
  obtain ⟨c,hc⟩ := bip
  have H (i j : V) : ((c i).val+G.dist i j)%2=(c j).val := by
    obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist i j
    rw [←hp]
    exact walk_parity G c (@hc) p
  have a := H x y
  have b := H y z
  have d := H x z
  have cx := (c x).isLt
  have cy := (c y).isLt
  have cz := (c z).isLt
  omega

private theorem sup_even {α : Type*} (S : Finset α) (f : α→ℕ)
    (h : ∀ x∈S,f x%2=0) : (S.sup f)%2=0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [sup_insert]
    change (max (f x) (s.sup f))%2=0
    have a := h x (mem_insert_self _ _)
    have b := ih (fun y hy=>h y (mem_insert_of_mem hy))
    by_cases q : f x ≤ s.sup f
    · simpa only [max_eq_right q] using b
    · simpa only [max_eq_left (le_of_not_ge q)] using a

variable [Fintype V] [DecidableEq V]

theorem bipartite_triameter_even (conn : G.Connected) (bip : G.IsBipartite) :
    TriangleFreeTriameter.triameter G%2=0 := by
  unfold TriangleFreeTriameter.triameter
  apply sup_even
  intro x _
  apply sup_even
  intro y _
  apply sup_even
  intro z _
  exact bipartite_triple_distance_even G conn bip x y z

theorem row5086 (conn : G.Connected) {m : ℕ}
    (h : 2*m+1=TriangleFreeTriameter.triameter G) : ¬G.IsBipartite := by
  intro b
  have even := bipartite_triameter_even G conn b
  omega

theorem row5087 {m : ℕ} (h : 2*m+1=TriangleFreeTriameter.triameter G) : ¬G.IsTree := by
  intro tr
  exact row5086 G tr.connected h tr.isBipartite

#print axioms row5086
#print axioms row5087
end MaximumMatchingAugment
