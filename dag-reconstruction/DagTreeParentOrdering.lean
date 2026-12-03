import DagDisconnected
import Mathlib.Combinatorics.SimpleGraph.Metric

open Finset SimpleGraph
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagKelly

namespace DagTreeParentOrdering

def EarlierNeighbor (G : Graph (n+1)) : Prop :=
  ∀ v≠0,∃ u,u<v ∧ (G u v=true ∨ G v u=true)

private theorem nearer_neighbor {V : Type} {W : SimpleGraph V} (co : W.Connected)
    (root v : V) (ne : v≠root) :
    ∃ u,W.Adj v u ∧ W.dist root u<W.dist root v := by
  obtain ⟨p,hp⟩ := (co v root).exists_walk_length_eq_dist
  cases p with
  | nil => exact (ne rfl).elim
  | @cons v u _ edge rest =>
    refine ⟨u,edge,?_⟩
    rw [dist_comm (u:=root) (v:=u),dist_comm (u:=root) (v:=v)]
    have b := W.dist_le rest
    simp only [Walk.length_cons] at hp
    omega

/-- Number the vertices from a root so that every other vertex has an
earlier weak neighbor. The numbered graph need not be forward. -/
theorem weak_numbering {G : Graph (n+1)} (co : WeakConnected G univ) :
    ∃ σ : Equiv.Perm (Fin (n+1)),EarlierNeighbor (rename G σ) := by
  let W := weakSimple G
  have C : W.Connected := (DagDisconnected.weak_univ_iff G).mp co
  let root : Fin (n+1) := 0
  let D (a b : Fin (n+1)) := decide (W.dist root a<W.dist root b)
  have wf : WellFounded (fun a b=>D a b=true) := by
    refine Subrelation.wf (fun {a b} h=>?_) (measure (W.dist root)).wf
    have d : W.dist root a<W.dist root b := of_decide_eq_true h
    exact d
  obtain ⟨σ,fw⟩ := topological_numbering D wf
  have root_eq : σ 0=root := by
    by_contra opposite
    obtain ⟨u,e,d⟩ := nearer_neighbor C root (σ 0) opposite
    have dd : (rename D σ) (σ.symm u) 0=true := by
      change D (σ (σ.symm u)) (σ 0)=true
      rw [σ.apply_symm_apply]
      exact decide_eq_true d
    exact (not_lt_of_ge (Fin.zero_le _)) (fw _ _ dd)
  refine ⟨σ,?_⟩
  intro v v0
  have ne : σ v≠root := fun h=>v0 (σ.injective (h.trans root_eq.symm))
  obtain ⟨u,e,d⟩ := nearer_neighbor C root (σ v) ne
  have dd : (rename D σ) (σ.symm u) v=true := by
    change D (σ (σ.symm u)) (σ v)=true
    rw [σ.apply_symm_apply]
    exact decide_eq_true d
  refine ⟨σ.symm u,fw _ _ dd,?_⟩
  change (G (σ (σ.symm u)) (σ v)=true ∨ G (σ v) (σ (σ.symm u))=true)
  rw [σ.apply_symm_apply]
  exact e.2.symm

#print axioms weak_numbering
end DagTreeParentOrdering
