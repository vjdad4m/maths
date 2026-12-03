import ClawFreeDiamondIndep
import Mathlib.Combinatorics.SimpleGraph.Diam

namespace ClawFreeDiamondWitness
open SimpleGraph
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

private def label (v : V) : ℕ :=
  ([0,1,1,1,2,2,3,4,5,5,6,7,8,8,9,10,11,11,12,12,13,13]:List ℕ)[v.val]!

private theorem edgeStep : ∀ x y : V,graph.Adj x y → label y≤label x+1 := by decide +kernel

private theorem walkStep {x y : V} (p : graph.Walk x y) : label y≤label x+p.length := by
  induction p with
  | nil => simp
  | cons e p ih =>
    have q := edgeStep _ _ e
    rw [Walk.length_cons]
    omega

theorem far : 13≤graph.dist (0:V) 21 := by
  obtain ⟨p,eq⟩ := (connected (0:V) 21).exists_walk_length_eq_dist
  have z := walkStep p
  rw [eq] at z
  have a : label (0:V)=0 := by decide +kernel
  have b : label (21:V)=13 := by decide +kernel
  omega

private def base (v : V) : V := if v.val≤10 then 10 else 11
private def fixDepth (v : V) : ℕ :=
  ([6,6,5,5,4,4,3,2,1,1,0,0,1,1,2,3,4,4,5,5,6,6]:List ℕ)[v.val]!

private theorem depth_zero : ∀ v : V,fixDepth v=0 → v=base v := by decide +kernel
private theorem depth_step : ∀ v : V,0<fixDepth v → ∃ w : V,
    base w=base v ∧ fixDepth w+1=fixDepth v ∧ graph.Adj w v := by decide +kernel
private theorem depth_cap : ∀ v : V,fixDepth v≤6 := by decide +kernel

private theorem center_path (v : V) : graph.dist (base v) v≤fixDepth v := by
  have proof (n : ℕ) : ∀ v : V,fixDepth v=n → graph.dist (base v) v≤n := by
    induction n with
    | zero =>
      intro v hv
      rw [←depth_zero v hv,dist_self]
    | succ n ih =>
      intro v hv
      obtain ⟨w,basew,dep,adj⟩ := depth_step v (by omega)
      have lo := ih w (by omega)
      rw [basew] at lo
      have run := connected.dist_triangle (u:=base v) (v:=w) (w:=v)
      have one := dist_eq_one_iff_adj.mpr adj
      omega
  exact proof (fixDepth v) v rfl

private theorem two_bases (v w : V) : graph.dist (base v) (base w)≤1 := by
  have h : graph.Adj (10:V) 11 := by decide +kernel
  unfold base
  split <;> split
  · simp
  · rw [dist_eq_one_iff_adj.mpr h]
  · rw [dist_eq_one_iff_adj.mpr h.symm]
  · simp

private theorem all_dist (v w : V) : graph.dist v w≤13 := by
  have v6 := (center_path v).trans (depth_cap v)
  have w6 := (center_path w).trans (depth_cap w)
  have b := two_bases v w
  have one := connected.dist_triangle (u:=v) (v:=base v) (w:=w)
  have two := connected.dist_triangle (u:=base v) (v:=base w) (w:=w)
  rw [SimpleGraph.dist_comm (u:=v) (v:=base v)] at one
  omega

theorem diameter_eq_thirteen : graph.diam=13 := by
  have bot := (connected_iff_ediam_ne_top (G:=graph)).mp connected
  have far_le := dist_le_diam bot (u:=(0:V)) (v:=21)
  have lo := far
  obtain ⟨v,w,eq⟩ := graph.exists_dist_eq_diam
  have cap := all_dist v w
  omega

theorem normalized1746_false : ¬2*graph.diam≤3*graph.indepNum-1 := by
  rw [diameter_eq_thirteen,indep_eq_eight]
  decide

#print axioms diameter_eq_thirteen
#print axioms normalized1746_false
end ClawFreeDiamondWitness
