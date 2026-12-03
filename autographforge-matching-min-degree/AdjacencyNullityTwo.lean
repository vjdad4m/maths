import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace AdjacencyNullityTwo
open SimpleGraph
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
private theorem identity (rank : (G.adjMatrix ℝ).rank≤2) {u v : V} (uv : G.Adj u v) (x y : V) :
    G.adjMatrix ℝ x y=G.adjMatrix ℝ u x*G.adjMatrix ℝ v y+
      G.adjMatrix ℝ v x*G.adjMatrix ℝ u y := by
  let A := G.adjMatrix ℝ
  let B : Matrix (Fin 3) (Fin 3) ℝ := A.submatrix ![u,v,x] ![u,v,y]
  have low : B.rank≤2 := (A.rank_submatrix_le _ _).trans rank
  have z : B.det=0 := by
    by_contra h
    have q := Matrix.rank_of_det_ne_zero h
    rw [Fintype.card_fin] at q
    omega
  have s (p q : V) : A p q=A q p := by simp [A,adjMatrix_apply,adj_comm]
  have huu : A u u=0 := by simp [A,adjMatrix_apply]
  have hvv : A v v=0 := by simp [A,adjMatrix_apply]
  have huv : A u v=1 := by simp [A,adjMatrix_apply,uv]
  have hvu : A v u=1 := by simp [A,adjMatrix_apply,uv.symm]
  rw [Matrix.det_fin_three] at z
  change A u u*A v v*A x y - A u u*A v y*A x v - A u v*A v u*A x y +
    A u v*A v y*A x u + A u y*A v u*A x v - A u y*A v v*A x u = 0 at z
  rw [huu,hvv,huv,hvu,s x u,s x v] at z
  change A x y=A u x*A v y+A v x*A u y
  linarith

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem triangle_free_of_bipartite (b : G.IsBipartite) : G.CliqueFree 3 := by
  obtain ⟨S,T,d⟩ := b.exists_isBipartiteWith
  intro K hk
  obtain ⟨f⟩ := (not_cliqueFree_iff_top_isContained _).mp (fun h=>h K hk)
  have st := d.mem_of_adj (f.toHom.map_adj (by decide : (0:Fin 3)≠1))
  have sx := d.mem_of_adj (f.toHom.map_adj (by decide : (0:Fin 3)≠2))
  have tx := d.mem_of_adj (f.toHom.map_adj (by decide : (1:Fin 3)≠2))
  have no : ∀ x∈S,x∉T := fun x hs ht=>Set.disjoint_left.mp d.disjoint hs ht
  rcases st with ⟨s0,t1⟩|⟨t0,s1⟩ <;> rcases sx with ⟨s0',t2⟩|⟨t0',s2⟩ <;>
    rcases tx with ⟨s1',t2'⟩|⟨t1',s2'⟩
  all_goals first | exact no _ s0 t0' | exact no _ s0' t0 | exact no _ s1 t1' | exact no _ s1' t1 | exact no _ s2 t2' | exact no _ s2' t2

omit [DecidableEq V] in
/-- Adjacency rank at most two forces one complete bipartite block plus isolated vertices. -/
theorem rank_two_structure (rank : (G.adjMatrix ℝ).rank≤2) {u v : V} (uv : G.Adj u v) :
    Disjoint (G.neighborSet u) (G.neighborSet v) ∧
    ∀ x y, G.Adj x y ↔
      (x∈G.neighborSet u ∧ y∈G.neighborSet v) ∨ (x∈G.neighborSet v ∧ y∈G.neighborSet u) := by
  refine ⟨Set.disjoint_left.mpr ?_,?_⟩
  · intro x xu xv
    change G.Adj u x at xu
    change G.Adj v x at xv
    have e := identity G rank uv x x
    norm_num [adjMatrix_apply,xu,xv] at e
  · intro x y
    have e := identity G rank uv x y
    change G.Adj x y ↔ (G.Adj u x ∧ G.Adj v y) ∨ (G.Adj v x ∧ G.Adj u y)
    by_cases ux : G.Adj u x <;> by_cases vx : G.Adj v x <;>
      by_cases uy : G.Adj u y <;> by_cases vy : G.Adj v y <;>
      by_cases xy : G.Adj x y
    all_goals solve
      | simp [ux,vx,uy,vy,xy]
      | exfalso; norm_num [adjMatrix_apply,ux,vx,uy,vy,xy] at e

omit [Fintype V] [DecidableEq V] in
private theorem hermitian : (G.adjMatrix ℝ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_adjMatrix G)

noncomputable def zeroCount : ℕ := Nat.card {i // (hermitian G).eigenvalues i=0}

theorem row5331 (zero : Fintype.card V≤zeroCount G+2) :
    G.IsBipartite := by
  classical
  have hc := Fintype.card_subtype_compl (fun i=>(hermitian G).eigenvalues i=0)
  have rank : (G.adjMatrix ℝ).rank≤2 := by
    rw [(hermitian G).rank_eq_card_non_zero_eigs,hc]
    unfold zeroCount at zero
    rw [Nat.card_eq_fintype_card] at zero
    omega
  by_cases h : ∃ u v,G.Adj u v
  · obtain ⟨u,v,e⟩ := h
    have ⟨disj,cross⟩ := rank_two_structure G rank e
    exact (show G.IsBipartiteWith (G.neighborSet u) (G.neighborSet v) from
      ⟨disj,fun {a b} e=>(cross a b).mp e⟩).isBipartite
  · exact (show G.IsBipartiteWith (∅ : Set V) ∅ from
      ⟨by simp,fun {a b} e=>(h ⟨a,b,e⟩).elim⟩).isBipartite

theorem row5332
    (zero : Fintype.card V≤zeroCount G+2) :
    G.CliqueFree 3 := triangle_free_of_bipartite G (row5331 G zero)

#print axioms row5331
#print axioms row5332
end AdjacencyNullityTwo
