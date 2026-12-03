import DiamondArmWitness
import TriangleFreeTriameter

namespace DiamondArmWitness
open SimpleGraph
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

private def heightNat (v : V) : ℕ :=
  if v.val=0 then 0 else
    ([1,2,2,3,4,5,5,6,7,8,8,9,9] : List ℕ)[(v.val-1)%13]!

private def height (v : V) : ℤ := heightNat v

private theorem down : ∀ v : V,v≠0 → ∃ u : V,u<v ∧ graph.Adj v u ∧ heightNat u+1=heightNat v :=
  by decide +kernel

private theorem near_zero (v : V) : graph.dist (0:V) v≤heightNat v := by
  have h (n : ℕ) : ∀ v : V,v.val=n → graph.dist (0:V) v≤heightNat v := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v vn
      by_cases e : v=0
      · subst v
        simp
      · obtain ⟨u,uv,vu,step⟩ := down v e
        have ul : u.val<n := by exact vn ▸ uv
        have next := ih u.val ul u rfl
        have one := dist_eq_one_iff_adj.mpr vu.symm
        have tri := connected.dist_triangle (u:=(0:V)) (v:=u) (w:=v)
        omega
  exact h v.val v rfl

private theorem height_le : ∀ v : V,heightNat v≤9 := by decide +kernel

private theorem pair_cap (u v : V) : graph.dist u v≤18 := by
  have a := (near_zero u).trans (height_le u)
  have b := (near_zero v).trans (height_le v)
  have t := connected.dist_triangle (u:=u) (v:=(0:V)) (w:=v)
  rw [SimpleGraph.dist_comm (u:=u) (v:=(0:V))] at t
  omega

private def signed (l r : ℕ) (v : V) : ℤ :=
  if (v.val-1)/13=l then -height v
  else if (v.val-1)/13=r then height v
  else 0

private theorem signed01 : ∀ u v : V,graph.Adj u v→signed 0 1 v≤signed 0 1 u+1 := by decide +kernel
private theorem signed02 : ∀ u v : V,graph.Adj u v→signed 0 2 v≤signed 0 2 u+1 := by decide +kernel
private theorem signed12 : ∀ u v : V,graph.Adj u v→signed 1 2 v≤signed 1 2 u+1 := by decide +kernel

private theorem walk_lower (f : V→ℤ) (step : ∀ u v,graph.Adj u v→f v≤f u+1)
    {u v : V} (w : graph.Walk u v) : f v-f u≤(w.length : ℤ) := by
  induction w with
  | nil => simp
  | cons e tail ih =>
    have h := step _ _ e
    simp only [Walk.length_cons,Nat.cast_add,Nat.cast_one]
    omega

private theorem gap_lower (f : V→ℤ) (step : ∀ u v,graph.Adj u v→f v≤f u+1)
    (u v : V) (h : f v-f u=18) : 18≤graph.dist u v := by
  obtain ⟨p,pn⟩ := (connected u v).exists_walk_length_eq_dist
  have q := walk_lower f step p
  rw [h,pn] at q
  omega

theorem triameter_ge_fifty_four : 54≤TriangleFreeTriameter.triameter graph := by
  have A : 18≤graph.dist (12 : V) 25 := gap_lower (signed 0 1) signed01 _ _ (by decide +kernel)
  have B : 18≤graph.dist (12 : V) 38 := gap_lower (signed 0 2) signed02 _ _ (by decide +kernel)
  have C : 18≤graph.dist (25 : V) 38 := gap_lower (signed 1 2) signed12 _ _ (by decide +kernel)
  have h := TriangleFreeTriameter.le_triameter graph
    (a:=(12:V)) (b:=(25:V)) (c:=(38:V)) (by decide) (by decide) (by decide)
  omega

theorem triameter_eq_fifty_four : TriangleFreeTriameter.triameter graph=54 := by
  refine le_antisymm ?_ triameter_ge_fifty_four
  unfold TriangleFreeTriameter.triameter
  apply Finset.sup_le
  intro a _
  apply Finset.sup_le
  intro b _
  apply Finset.sup_le
  intro c _
  have x := pair_cap a b
  have y := pair_cap a c
  have z := pair_cap b c
  omega

#print axioms triameter_eq_fifty_four
theorem normalized1757_false : ¬TriangleFreeTriameter.triameter graph≤3*graph.indepNum := by
  have a := triameter_ge_fifty_four
  have b := independence_le_sixteen
  omega

#print axioms triameter_ge_fifty_four
#print axioms normalized1757_false
end DiamondArmWitness
