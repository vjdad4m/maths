import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Exact cyclic metric for arbitrary cycle order. -/
namespace CompleteCycle
open SimpleGraph Finset
set_option maxHeartbeats 8000000

abbrev CV (k : ℕ) := Fin (k+3)
def gap {k : ℕ} (v : CV k) : ℕ := min v.val (k+3-v.val)
def cyclicDistance {k : ℕ} (u v : CV k) := gap (v-u)

private theorem val_succ {k : ℕ} (p : CV k) :
    (p+1).val=(p.val+1)%(k+3) := by
  have h : ((1 : CV k)).val=1 := by simp
  rw [Fin.val_add,h]

private theorem gap_zero {k : ℕ} (p : CV k) : gap p=0 ↔ p=0 := by
  unfold gap
  have lt := p.isLt
  have eq : p=0 ↔ p.val=0 := by rw [Fin.ext_iff]; simp
  rw [eq]
  omega

private theorem succ_lipschitz {k : ℕ} (p : CV k) :
    gap (p+1)≤gap p+1 ∧ gap p≤gap (p+1)+1 := by
  have h := p.isLt
  have w : (p+1).val=p.val+1 ∨ ((p+1).val=0 ∧ p.val+1=k+3) := by
    by_cases W : p.val+1<k+3
    · exact Or.inl (by rw [val_succ,Nat.mod_eq_of_lt W])
    · have e : p.val+1=k+3 := by omega
      exact Or.inr ⟨by rw [val_succ,e,Nat.mod_self],e⟩
  unfold gap
  omega

private theorem gap_descend {k : ℕ} {p : CV k} (p0 : p≠0) :
    gap (p-1)+1=gap p ∨ gap (p+1)+1=gap p := by
  have q : 0<p.val := by
    by_contra n
    apply p0
    apply Fin.ext
    change p.val=0
    omega
  have h := p.isLt
  by_cases H : p.val≤k+3-p.val
  · left
    have le : (1 : CV k)≤p := by change 1≤p.val; omega
    have prev : (p-1).val=p.val-1 := by rw [Fin.sub_val_of_le le]; simp
    unfold gap
    omega
  · right
    rw [gap,gap,val_succ]
    by_cases W : p.val+1<k+3
    · rw [Nat.mod_eq_of_lt W]
      omega
    · have e : p.val+1=k+3 := by omega
      rw [e,Nat.mod_self]
      omega

private theorem cyclic_edge_bound {k : ℕ} (x y z : CV k)
    (ad : (cycleGraph (k+3)).Adj y z) : cyclicDistance x z≤cyclicDistance x y+1 := by
  rcases cycleGraph_adj.mp ad with h|h
  · have Y : y=z+1 := sub_eq_iff_eq_add'.mp h
    change gap (z-x)≤gap (y-x)+1
    rw [Y,add_sub_right_comm]
    exact (succ_lipschitz (z-x)).2
  · have Z : z=y+1 := sub_eq_iff_eq_add'.mp h
    change gap (z-x)≤gap (y-x)+1
    rw [Z,add_sub_right_comm]
    exact (succ_lipschitz (y-x)).1

private theorem cyclic_descend {k : ℕ} (x y : CV k) (ne : x≠y) :
    ∃ z,(cycleGraph (k+3)).Adj z y ∧ cyclicDistance x z+1=cyclicDistance x y := by
  have nz : y-x≠0 := sub_ne_zero.mpr ne.symm
  rcases gap_descend nz with h|h
  · have A : (cycleGraph (k+3)).Adj (y-1) y := by
      apply cycleGraph_adj.mpr
      right
      simp
    exact ⟨y-1,A,by simpa only [cyclicDistance,sub_right_comm] using h⟩
  · have A : (cycleGraph (k+3)).Adj (y+1) y := by
      apply cycleGraph_adj.mpr
      left
      simp
    exact ⟨y+1,A,by simpa only [cyclicDistance,add_sub_right_comm] using h⟩

theorem cyclic_metric {k : ℕ} (x y : CV k) :
    (cycleGraph (k+3)).dist x y=cyclicDistance x y := by
  let G := cycleGraph (k+3)
  have zero (a b : CV k) : cyclicDistance a b=0↔a=b := by
    rw [cyclicDistance,gap_zero,sub_eq_zero,eq_comm]
  have attained (a b : CV k) : ∃ p : G.Walk a b,p.length=cyclicDistance a b := by
    generalize hv : cyclicDistance a b = m
    induction m generalizing b with
    | zero =>
      obtain rfl := (zero a b).mp hv
      exact ⟨.nil,rfl⟩
    | succ m ih =>
      have ne : a≠b := by rintro rfl; have H := (zero a a).mpr rfl; omega
      obtain ⟨z,zy,drop⟩ := cyclic_descend a b ne
      obtain ⟨p,e⟩ := ih z (by omega)
      exact ⟨p.concat zy,by simp [e]⟩
  have lb {a b : CV k} (w : G.Walk a b) : cyclicDistance x b≤cyclicDistance x a+w.length := by
    induction w with
    | nil => simp
    | cons e _ ih =>
      have step := cyclic_edge_bound x _ _ e
      simp only [Walk.length_cons]
      omega
  obtain ⟨p,ep⟩ := attained x y
  obtain ⟨t,et⟩ := p.reachable.exists_walk_length_eq_dist
  have l := lb t
  rw [(zero x x).mpr rfl,zero_add,et] at l
  exact le_antisymm ((dist_le p).trans_eq ep) l

theorem dist_ordered {k : ℕ} (a b : CV k) (ab : a≤b) :
    (cycleGraph (k+3)).dist a b=min (b.val-a.val) (k+3-(b.val-a.val)) := by
  rw [cyclic_metric,cyclicDistance,gap,Fin.sub_val_of_le ab]

#print axioms cyclic_metric
end CompleteCycle
