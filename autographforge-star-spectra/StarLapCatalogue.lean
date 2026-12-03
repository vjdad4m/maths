import StarLapCographMax
import StarAdjacencyRows

open Finset Matrix SimpleGraph Polynomial StarCoordinates StarCographIso
namespace StarMatrixPolynomials

private theorem max_degree_exact {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) [DecidableRel G.Adj] (hn : 2≤Fintype.card U)
    (tr : G.IsTree) (p4 : P4Free G) : G.maxDegree=Fintype.card U-1 := by
  obtain ⟨m,sz,⟨F⟩⟩ := nontrivial_cograph_tree_iso hn tr p4
  have lb : m+1≤G.maxDegree := by
    have z := G.degree_le_maxDegree (F none)
    simpa only [F.degree_eq,StarLapDegrees.center] using z
  have up : G.maxDegree≤m+1 := G.maxDegree_le_of_forall_degree_le _ (fun v=>by
    have e := G.degree_lt_card_verts v
    omega)
  omega

theorem row1345 {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) [DecidableRel G.Adj] (hn : 2≤Fintype.card U)
    (tr : G.IsTree) (p4 : P4Free G) :
    IsGreatest {a : ℝ | ((G.lapMatrix ℝ).charpoly).IsRoot a} ((G.maxDegree:ℝ)+1) := by
  have h : G.maxDegree+1=Fintype.card U := by
    have e := max_degree_exact G hn tr p4
    omega
  have eq : (G.maxDegree:ℝ)+1=(Fintype.card U:ℝ) := by exact_mod_cast h
  rw [eq]
  exact cograph_tree_lap_greatest G hn tr p4

theorem row1288 {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) [DecidableRel G.Adj] (hn : 2≤Fintype.card U)
    (tr : G.IsTree) (p4 : P4Free G) :
    IsGreatest {a : ℝ | ((G.lapMatrix ℝ).charpoly).IsRoot a}
      ((((G.adjMatrix ℝ).charpoly.rootMultiplicity 0):ℝ)+2) := by
  have e := max_degree_exact G hn tr p4
  have z := StarAdjacencyRows.row1432 G hn tr p4
  have h : (G.adjMatrix ℝ).charpoly.rootMultiplicity 0+2=Fintype.card U := by omega
  have eq : (((G.adjMatrix ℝ).charpoly.rootMultiplicity 0):ℝ)+2=(Fintype.card U:ℝ) :=
    by exact_mod_cast h
  rw [eq]
  exact cograph_tree_lap_greatest G hn tr p4

theorem row1320 {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) [DecidableRel G.Adj] (hn : 2≤Fintype.card U)
    (tr : G.IsTree) (p4 : P4Free G) :
    IsGreatest {a : ℝ | ((G.lapMatrix ℝ).charpoly).IsRoot a} ((G.edgeFinset.card:ℝ)+1) := by
  have h : G.edgeFinset.card+1=Fintype.card U := by
    have e := tr.card_edgeFinset
    omega
  have eq : (G.edgeFinset.card:ℝ)+1=(Fintype.card U:ℝ) := by exact_mod_cast h
  rw [eq]
  exact cograph_tree_lap_greatest G hn tr p4

private theorem unique_greatest {A : Set ℝ} {a x : ℝ} (h : IsGreatest A a) (q : IsGreatest A x) :
    a=x := le_antisymm (q.2 h.1) (h.2 q.1)

theorem row1393 {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) [DecidableRel G.Adj] (hn : 2≤Fintype.card U)
    (tr : G.IsTree) (p4 : P4Free G) {a : ℝ}
    (h : IsGreatest {x : ℝ | ((G.lapMatrix ℝ).charpoly).IsRoot x} a) :
    a-2=((G.adjMatrix ℝ).charpoly.rootMultiplicity 0:ℝ) := by
  have e := unique_greatest h (row1288 G hn tr p4)
  linarith

theorem row1418 {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) [DecidableRel G.Adj] (hn : 2≤Fintype.card U)
    (tr : G.IsTree) (p4 : P4Free G) {a : ℝ}
    (h : IsGreatest {x : ℝ | ((G.lapMatrix ℝ).charpoly).IsRoot x} a) :
    a-1=(G.edgeFinset.card:ℝ) := by
  have e := unique_greatest h (row1320 G hn tr p4)
  linarith

theorem row1426 {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) [DecidableRel G.Adj] (hn : 2≤Fintype.card U)
    (tr : G.IsTree) (p4 : P4Free G) {a : ℝ}
    (h : IsGreatest {x : ℝ | ((G.lapMatrix ℝ).charpoly).IsRoot x} a) :
    a-1=(G.maxDegree:ℝ) := by
  have e := unique_greatest h (row1345 G hn tr p4)
  linarith

#print axioms row1320
#print axioms row1393
#print axioms row1418
#print axioms row1426
#print axioms row1345
#print axioms row1288
end StarMatrixPolynomials
