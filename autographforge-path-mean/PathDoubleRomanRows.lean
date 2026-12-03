import DoubleRomanPathExact
import PathOuterRoman
import TraceableBurn

open Finset SimpleGraph ChordalRestrained ClawFreeTree OuterDiameter
open RomanDiameter (doubleRomanNumber)
open private singleton_outer from ExactPathDiameterOuter
open private neighbors_cap from ExactPathTotal
open scoped BigOperators

namespace PathDoubleRomanRows
set_option maxHeartbeats 2800000
set_option linter.unusedSimpArgs false

def Satisfies (n : ℕ) : Prop := n≤15 ∨ (n≤26 ∧ n%3≠0)

private theorem arith (n : ℕ) (hn : 4≤n) :
    ((n-2 : ℕ) : ℚ)≤(11/12 : ℚ)*((n+(if n%3=0 then 0 else 1) : ℕ):ℚ)-3/4 ↔ Satisfies n := by
  have e : (((n-2 : ℕ) : ℚ)≤(11/12 : ℚ)*((n+(if n%3=0 then 0 else 1) : ℕ):ℚ)-3/4) ↔
      (12*((n-2:ℕ):ℚ)+9≤11*((n+(if n%3=0 then 0 else 1) : ℕ):ℚ)) :=
    by constructor <;> intro h <;> linarith
  rw [e]
  have c : (12*((n-2:ℕ):ℚ)+9≤11*((n+(if n%3=0 then 0 else 1) : ℕ):ℚ)) ↔
      12*(n-2)+9≤11*(n+(if n%3=0 then 0 else 1)) := by exact_mod_cast Iff.rfl
  rw [c]
  unfold Satisfies
  by_cases z : n%3=0 <;> simp [z] <;> omega

/-- Exact truth range of the failed double Roman bound in physical row 2419. -/
theorem row2419_exact {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2≤Fintype.card V)
    (tree : G.IsTree) (cl : ClawFreeTree.ClawFree G) :
    (gamma G : ℚ)≤(11/12 : ℚ)*doubleRomanNumber G-3/4 ↔ Satisfies (Fintype.card V) := by
  obtain ⟨n,len,⟨F⟩⟩ := claw_free_tree_path G tree cl
  rw [←DoubleRomanPathExact.number_iso F,DoubleRomanPathExact.exact _ (by omega),←len]
  by_cases h : 4≤n+1
  · rw [ExactPathOuterMaximal.exact_outer G h F]
    exact arith (n+1) h
  · let a : Fin (n+1) := ⟨0,by omega⟩
    let b : Fin (n+1) := ⟨1,by omega⟩
    have ab : G.Adj (F a) (F b) := F.map_rel_iff.mpr (pathGraph_adj.mpr (.inl rfl))
    have z : gamma G≤((univ : Finset V).erase (F a)).card :=
      Nat.sInf_le ⟨_,singleton_outer G ab,rfl⟩
    rw [card_erase_of_mem (mem_univ _),card_univ,←len] at z
    have zg : gamma G≤2 := by omega
    have f : (gamma G : ℚ)≤2 := by exact_mod_cast zg
    have e : n+1+(if (n+1)%3=0 then 0 else 1)=3 := by split <;> omega
    have s : Satisfies (n+1) := Or.inl (by omega)
    rw [e]
    simp only [s,iff_true]
    linarith

theorem row1823 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2≤Fintype.card V)
    (tree : G.IsTree) (cl : ClawFreeTree.ClawFree G) :
    (1/3 : ℚ)*doubleRomanNumber G≤TraceableBurn.slater G := by
  obtain ⟨n,len,⟨F⟩⟩ := claw_free_tree_path G tree cl
  rw [←DoubleRomanPathExact.number_iso F,DoubleRomanPathExact.exact _ (by omega)]
  have cap (v : V) : G.degree v≤2 := by
    obtain ⟨i,rfl⟩ := F.surjective v
    rw [F.degree_eq]
    exact neighbors_cap i
  have w := TraceableBurn.card_le_thrice_slater G cap
  rw [←len] at w
  have up : n+1+(if (n+1)%3=0 then 0 else 1)≤3*TraceableBurn.slater G := by split <;> omega
  have up' : ((n+1+(if (n+1)%3=0 then 0 else 1) : ℕ):ℚ)≤3*(TraceableBurn.slater G:ℚ) :=
    by exact_mod_cast up
  linarith

noncomputable def meanDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  ((∑ v,G.degree v : ℕ):ℚ)/Fintype.card V

theorem row2519 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2≤Fintype.card V)
    (tree : G.IsTree) (cl : ClawFreeTree.ClawFree G) :
    (1/3 : ℚ)*G.maxDegree+2/3≤meanDegree G := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have ec := tree.card_edgeFinset
  have exactEdges : G.edgeFinset.card=Fintype.card V-1 := by omega
  rw [exactEdges] at hsum
  have pq : (0:ℚ)<Fintype.card V := by exact_mod_cast (show 0<Fintype.card V by omega)
  unfold meanDegree
  rw [hsum,le_div_iff₀ pq]
  by_cases small : Fintype.card V=2
  · have cap : G.maxDegree≤1 := G.maxDegree_le_of_forall_degree_le 1 (fun v=>by
      have s := G.degree_lt_card_verts v
      omega)
    have q : (G.maxDegree:ℚ)≤1 := by exact_mod_cast cap
    rw [small]
    norm_num
    linarith
  · obtain ⟨n,len,⟨F⟩⟩ := claw_free_tree_path G tree cl
    have cap : G.maxDegree≤2 := G.maxDegree_le_of_forall_degree_le 2 (fun v=>by
      obtain ⟨i,rfl⟩ := F.surjective v
      rw [F.degree_eq]
      exact neighbors_cap i)
    have q : (G.maxDegree:ℚ)≤2 := by exact_mod_cast cap
    have c : (3:ℚ)≤Fintype.card V := by exact_mod_cast (show 3≤Fintype.card V by omega)
    have pp := mul_le_mul_of_nonneg_right (show (1/3:ℚ)*(G.maxDegree:ℚ)+2/3≤4/3 by linarith) pq.le
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤Fintype.card V)]
    norm_num
    linarith

#print axioms row2419_exact
#print axioms row1823
#print axioms row2519
end PathDoubleRomanRows
