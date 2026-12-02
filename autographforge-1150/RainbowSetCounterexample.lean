import TreeRainbowTriameter
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace TreeTriameter.SetCounterexample
open Finset SimpleGraph
abbrev P := pathGraph 9

private def paint : Fin 9→Finset (Fin 3) :=
  ![{2},∅,{0,1},∅,{2},∅,{0,1},∅,{2}]

private theorem valid : DegreeTwoRainbow.Rainbow P paint := by
  intro a e j
  fin_cases a
  · exact False.elim ((by decide : paint 0≠∅) e)
  · fin_cases j
    · exact ⟨2,pathGraph_adj.mpr (by decide),by decide⟩
    · exact ⟨2,pathGraph_adj.mpr (by decide),by decide⟩
    · exact ⟨0,pathGraph_adj.mpr (by decide),by decide⟩
  · exact False.elim ((by decide : paint 2≠∅) e)
  · fin_cases j
    · exact ⟨2,pathGraph_adj.mpr (by decide),by decide⟩
    · exact ⟨2,pathGraph_adj.mpr (by decide),by decide⟩
    · exact ⟨4,pathGraph_adj.mpr (by decide),by decide⟩
  · exact False.elim ((by decide : paint 4≠∅) e)
  · fin_cases j
    · exact ⟨6,pathGraph_adj.mpr (by decide),by decide⟩
    · exact ⟨6,pathGraph_adj.mpr (by decide),by decide⟩
    · exact ⟨4,pathGraph_adj.mpr (by decide),by decide⟩
  · exact False.elim ((by decide : paint 6≠∅) e)
  · fin_cases j
    · exact ⟨6,pathGraph_adj.mpr (by decide),by decide⟩
    · exact ⟨6,pathGraph_adj.mpr (by decide),by decide⟩
    · exact ⟨8,pathGraph_adj.mpr (by decide),by decide⟩
  · exact False.elim ((by decide : paint 8≠∅) e)

private theorem rise {a b : Fin 9} (p : P.Walk a b) : b.val≤a.val+p.length := by
  induction p with
  | nil => simp
  | @cons a b c e p ih =>
    rcases pathGraph_adj.mp e with d|d <;> simp only [Walk.length_cons] <;> omega

private theorem lower (a b : Fin 9) : b.val-a.val≤P.dist a b := by
  obtain ⟨p,h⟩ := (pathGraph_connected 8).exists_walk_length_eq_dist a b
  have E := rise p
  change p.length=P.dist a b at h
  omega

theorem fails_with_set_labels :
    ∃ f : Fin 9→Finset (Fin 3),DegreeTwoRainbow.Rainbow P f ∧
      2*(∑ x,(f x).card)<P.dist 0 4+P.dist 4 8+P.dist 8 0 := by
  refine ⟨paint,valid,?_⟩
  have n : (∑ x,(paint x).card)=7 := by decide
  have A := lower 0 4
  have B := lower 4 8
  have C := lower 0 8
  change 4≤P.dist 0 4 at A
  change 4≤P.dist 4 8 at B
  change 8≤P.dist 0 8 at C
  rw [n,show P.dist 8 0=P.dist 0 8 from dist_comm]
  omega

#print axioms fails_with_set_labels
end TreeTriameter.SetCounterexample
