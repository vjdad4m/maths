import PathMaximalWitness
import CycleRomanLower

namespace PathMaximalRoman
open Finset SimpleGraph ClawFreeTree CompleteCycle
open private neighbors_cap from ExactPathTotal
open scoped BigOperators
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def MaximalSizes {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Set ℕ :=
  {n|∃ M : MatchingTotal.Family V,MatchingTotal.MaxMatching (MatchingTotal.edges G) M ∧ M.card=n}

noncomputable def minimumMaximal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ := sInf (MaximalSizes G)

private instance (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun a b=>decidable_of_iff (a.val+1=b.val ∨ b.val+1=a.val) pathGraph_adj.symm

theorem max_lower_roman {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2≤Fintype.card V)
    (tree : G.IsTree) (cl : ClawFreeTree.ClawFree G) :
    2*minimumMaximal G≤romanNumber G := by
  obtain ⟨n,len,⟨F⟩⟩ := claw_free_tree_path G tree cl
  obtain ⟨M,m,b⟩ := finite_matching_witness (by omega) F
  have lower : minimumMaximal G≤M.card := Nat.sInf_le (show M.card∈MaximalSizes G from ⟨M,m,rfl⟩)
  have z := roman_degree_two_lower G (fun v=>by
    obtain ⟨x,rfl⟩ := F.surjective v
    rw [F.degree_eq]
    exact neighbors_cap x)
  omega

#print axioms max_lower_roman
end PathMaximalRoman
