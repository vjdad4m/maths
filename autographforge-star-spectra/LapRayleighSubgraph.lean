import RealMatrixRayleighBound

open Finset Matrix Polynomial SimpleGraph
open scoped BigOperators
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2600000
variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
variable (H : SimpleGraph U) (G : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel G.Adj]

/-- Every Laplacian spectral upper bound of a host also bounds the
Rayleigh quotient of an arbitrary injectively embedded edge subgraph.
Nonedges need not be preserved. -/
theorem rayleigh_bound_subgraph (e : U ↪ V)
    (edges : ∀ i j,H.Adj i j → G.Adj (e i) (e j)) (s : ℝ)
    (bound : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤s) (x : U→ℝ) :
    x ⬝ᵥ ((H.lapMatrix ℝ) *ᵥ x)≤s*(x ⬝ᵥ x) := by
  classical
  let T : Finset V := univ.map e
  let y : V→ℝ := fun v => if h : ∃ u,e u=v then x (Classical.choose h) else 0
  have act (u : U) : y (e u)=x u := by
    unfold y
    rw [dif_pos ⟨u,rfl⟩]
    rw [e.injective (Classical.choose_spec (show ∃ a,e a=e u from ⟨u,rfl⟩))]
  have empty (v : V) (hn : v∉T) : y v=0 := by
    unfold y
    apply dif_neg
    rintro ⟨u,rfl⟩
    exact hn (mem_map.mpr ⟨u,mem_univ _,rfl⟩)
  have norm : y ⬝ᵥ y=x ⬝ᵥ x := by
    unfold dotProduct
    rw [←sum_subset (show T⊆univ from subset_univ _) (fun i _ h => by simp [empty i h])]
    simp only [T,sum_map,act]
  let w : V→V→ℝ := fun i j=>if G.Adj i j then (y i-y j)^2 else 0
  have wpos (i j : V) : 0≤w i j := by
    unfold w
    split <;> positivity
  have keep : (∑ i,∑ j,if H.Adj i j then (x i-x j)^2 else 0)≤∑ i,∑ j,w (e i) (e j) := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    by_cases h : H.Adj i j
    · simp [w,h,edges i j h,act]
    · simpa [h] using wpos (e i) (e j)
  have expand (u : U) : (∑ j,w (e u) (e j)) ≤ ∑ j,w (e u) j := by
    rw [←show (∑ j∈T,w (e u) j)=∑ j,w (e u) (e j) by simp [T]]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => wpos _ _)
  have whole : (∑ i,∑ j,w (e i) (e j))≤∑ i,∑ j,w i j := by
    calc
    _ ≤ ∑ i,∑ j,w (e i) j := sum_le_sum (fun i _=>expand i)
    _ = ∑ i∈T,∑ j,w i j := by simp [T]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>sum_nonneg fun j _=>wpos _ _)
  have energy : x ⬝ᵥ ((H.lapMatrix ℝ) *ᵥ x)≤y ⬝ᵥ ((G.lapMatrix ℝ) *ᵥ y) := by
    rw [←Matrix.toLinearMap₂'_apply',←Matrix.toLinearMap₂'_apply',H.lapMatrix_toLinearMap₂' ℝ,
      G.lapMatrix_toLinearMap₂' ℝ]
    exact div_le_div_of_nonneg_right (keep.trans whole) (by norm_num)
  exact energy.trans (by simpa only [norm] using rayleigh_bound _ s (G.isHermitian_lapMatrix (R:=ℝ)) bound y)

#print axioms rayleigh_bound_subgraph
end LapComplement
