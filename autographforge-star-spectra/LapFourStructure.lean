import LapFourAlternation
import LapLargestRoot

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2600000
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A nonempty union of components with a two-coloring, each vertex of
degree exactly two in the ambient graph. -/
def ClosedBipartiteTwoRegular : Prop :=
  ∃ (W : Set V) (color : V→Bool), W.Nonempty ∧
    (∀ i∈W,G.degree i=2) ∧
    (∀ i∈W,∀ j,G.Adj i j → j∈W ∧ color i≠color j)

theorem root_four_iff_closed_bipartite (cap : ∀ i,G.degree i≤2) :
    (G.lapMatrix ℝ).charpoly.IsRoot 4 ↔ ClosedBipartiteTwoRegular G := by
  classical
  rw [root_four_iff G cap]
  constructor
  · rintro ⟨f,ne,alt,supp⟩
    let W : Set V := {i | f i≠0}
    let col : V→Bool := fun i=>decide (0<f i)
    have nonempty : W.Nonempty := by
      by_contra! h
      exact ne (funext fun i=>by
        have e : i∉W := by rw [h]; simp
        exact not_not.mp e)
    refine ⟨W,col,nonempty,?_ ,?_⟩
    · intro i h
      have q := cap i
      by_contra! z
      exact h (supp i (by omega))
    · intro i hi j ij
      have e := alt i j ij
      have hfi : f i≠0 := hi
      have hfj : f j≠0 := fun z=>hfi (by linarith only [e,z])
      refine ⟨hfj,?_⟩
      rcases lt_or_gt_of_ne hfi with h|h
      · have hj : 0<f j := by linarith only [e,h]
        simp [col,not_lt_of_ge h.le,hj]
      · have hj : f j<0 := by linarith only [e,h]
        simp [col,h,not_lt_of_ge hj.le]
  · rintro ⟨W,col,nonempty,deg,adj⟩
    let f : V→ℝ := fun i=> if i∈W then if col i then 1 else -1 else 0
    have ne : f≠0 := by
      obtain ⟨i,hi⟩ := nonempty
      intro e
      have q := congrFun e i
      cases h : col i <;> norm_num [f,hi,h] at q
    refine ⟨f,ne,?_ ,?_⟩
    · intro i j ij
      by_cases hi : i∈W
      · obtain ⟨hj,hc⟩ := adj i hi j ij
        cases a : col i <;> cases b : col j <;> first | (exfalso; exact hc (a.trans b.symm)) | norm_num [f,hi,hj,a,b]
      · have hj : j∉W := fun h=>hi (adj j h i ij.symm).1
        simp [f,hi,hj]
    · intro i hi
      have h : i∉W := fun h=>by linarith only [deg i h,hi]
      simp [f,h]

/-- Exact structural criterion for the strict Laplacian threshold 4. -/
theorem lap_lt_four_iff :
    (∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a<4) ↔
      (∀ i,G.degree i≤2) ∧ ¬ClosedBipartiteTwoRegular G := by
  constructor
  · intro h
    have q := degree_le_two_of_lap_lt_four G h
    refine ⟨q,fun p=>?_⟩
    exact (lt_irrefl (4:ℝ)) (h _ ((root_four_iff_closed_bipartite G q).mpr p))
  · rintro ⟨q,no⟩ a r
    have ub := lapRoot_le_four G q a r
    refine lt_of_le_of_ne ub fun p=>?_
    exact no ((root_four_iff_closed_bipartite G q).mp (p ▸ r))

#print axioms lap_lt_four_iff
end LapComplement
