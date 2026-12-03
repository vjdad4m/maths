import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic
open SimpleGraph Finset
namespace LapComplement
local instance (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun a b => decidable_of_iff (a.val+1=b.val ∨ b.val+1=a.val) pathGraph_adj.symm

theorem path_degree_le_two (n : ℕ) (v : Fin n) : (pathGraph n).degree v≤2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ :=
    two_lt_card.mp (show 2<((pathGraph n).neighborFinset v).card from h)
  have e1 := pathGraph_adj.mp ((mem_neighborFinset _ _ _).mp ha)
  have e2 := pathGraph_adj.mp ((mem_neighborFinset _ _ _).mp hb)
  have e3 := pathGraph_adj.mp ((mem_neighborFinset _ _ _).mp hc)
  have h1 : a.val≠b.val := fun e => ab (Fin.ext e)
  have h2 : a.val≠c.val := fun e => ac (Fin.ext e)
  have h3 : b.val≠c.val := fun e => bc (Fin.ext e)
  omega

#print axioms path_degree_le_two
end LapComplement
