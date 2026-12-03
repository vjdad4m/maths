import RealMatrixRayleighBound

open Finset Matrix Polynomial SimpleGraph
open scoped BigOperators
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2600000
variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
variable (H : SimpleGraph U) (G : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel G.Adj]

/-- An extra edge between unequal extended coordinates increases the
Rayleigh quotient strictly, including an edge leaving the image. -/
theorem rayleigh_strict_subgraph (e : U ↪ V)
    (edges : ∀ i j,H.Adj i j → G.Adj (e i) (e j)) (s : ℝ)
    (bound : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤s) (x : U→ℝ)
    (extra : (∃ i j, ¬H.Adj i j ∧ G.Adj (e i) (e j) ∧ x i≠x j) ∨
      (∃ i v, (∀ j,e j≠v) ∧ G.Adj (e i) v ∧ x i≠0)) :
    x ⬝ᵥ ((H.lapMatrix ℝ) *ᵥ x)<s*(x ⬝ᵥ x) := by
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
  have strict : (∑ i,∑ j,if H.Adj i j then (x i-x j)^2 else 0)<∑ i,∑ j,w i j := by
    rcases extra with ⟨i,j,h,adj,ne⟩|⟨i,v,out,adj,ne⟩
    · apply lt_of_lt_of_le _ whole
      apply sum_lt_sum
      · intro a _
        apply sum_le_sum
        intro b _
        by_cases k : H.Adj a b
        · simp [w,k,edges a b k,act]
        · simpa only [k,if_false] using wpos (e a) (e b)
      · refine ⟨i,mem_univ _,?_⟩
        apply sum_lt_sum
        · intro b _
          by_cases k : H.Adj i b
          · simp [w,k,edges i b k,act]
          · simpa only [k,if_false] using wpos (e i) (e b)
        · exact ⟨j,mem_univ _,by simpa only [h,adj,w,act,if_true,if_false]
            using sq_pos_of_ne_zero (sub_ne_zero.mpr ne)⟩
    · apply lt_of_le_of_lt keep
      have nv : v∉T := by
        intro hv
        obtain ⟨b,_,h⟩ := mem_map.mp hv
        exact out b h
      have strictRow : (∑ j,w (e i) (e j))<∑ j,w (e i) j := by
        rw [←show (∑ j∈T,w (e i) j)=∑ j,w (e i) (e j) by simp [T]]
        apply sum_lt_sum_of_subset (subset_univ _) (mem_univ v) nv
        · simpa only [w,adj,if_true,act,empty v nv,sub_zero] using sq_pos_of_ne_zero ne
        · exact fun j _ _=>wpos (e i) j
      refine lt_of_lt_of_le (sum_lt_sum (fun a _=>expand a) ⟨i,mem_univ _,strictRow⟩) ?_
      calc
        (∑ a,∑ j,w (e a) j) = ∑ a∈T,∑ j,w a j := by simp [T]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun a _ _=>sum_nonneg fun j _=>wpos a j)
  have energy : x ⬝ᵥ ((H.lapMatrix ℝ) *ᵥ x)<y ⬝ᵥ ((G.lapMatrix ℝ) *ᵥ y) := by
    rw [←Matrix.toLinearMap₂'_apply',←Matrix.toLinearMap₂'_apply',H.lapMatrix_toLinearMap₂' ℝ,
      G.lapMatrix_toLinearMap₂' ℝ]
    exact div_lt_div_of_pos_right strict (by norm_num)
  exact energy.trans_le (by simpa only [norm] using rayleigh_bound _ s (G.isHermitian_lapMatrix (R:=ℝ)) bound y)

#print axioms rayleigh_strict_subgraph
end LapComplement
