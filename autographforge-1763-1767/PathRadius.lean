import PathTotalDomination
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace ClawFreeTree
open Finset SimpleGraph CompleteCycle

private theorem walk_moves {n : ℕ} {a b : Fin n} (w : (pathGraph n).Walk a b) :
    b.val≤a.val+w.length := by
  induction w with
  | nil => simp
  | cons h q ih =>
    have e := pathGraph_adj.mp h
    rw [Walk.length_cons]
    omega

private theorem path_far_endpoints {V : Type*} (G : SimpleGraph V) {n : ℕ} (hn : 2≤n)
    (F : pathGraph n ≃g G) : ∃ a b,n-1≤G.dist a b := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨n-1,by omega⟩
  obtain ⟨walk,e⟩ := (pathGraph_preconnected n a b).exists_walk_length_eq_dist
  have m := walk_moves walk
  rw [e] at m
  refine ⟨F a,F b,?_⟩
  rw [iso_dist F]
  simpa [a,b] using m

theorem radius_ge_half {V : Type*} [Fintype V] (G : SimpleGraph V) {n : ℕ} (hn : 2≤n)
    (con : G.Connected) (F : pathGraph n ≃g G) : n/2≤radiusNat G := by
  obtain ⟨a,b,far⟩ := path_far_endpoints G hn F
  let R : Set ℕ := {r | ∃ x : V,∀ y,G.dist x y≤r}
  have non : R.Nonempty := ⟨univ.sup (G.dist a),a,fun y=>Finset.le_sup (mem_univ y)⟩
  have h := Nat.sInf_mem non
  change ∃ x : V,∀ y,G.dist x y≤radiusNat G at h
  obtain ⟨x,h⟩ := h
  have t := con.dist_triangle (u:=a) (v:=x) (w:=b)
  have p := h a
  rw [SimpleGraph.dist_comm (u:=x) (v:=a)] at p
  have q := h b
  omega

theorem normalized1763 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n2 : 2≤Fintype.card V) (ht : G.IsTree) (hc : ClawFree G) :
    totalNumber G-1≤radiusNat G := by
  obtain ⟨n,size,⟨F⟩⟩ := claw_free_tree_path G ht hc
  have nn : 2≤n+1 := by omega
  have h := total_le_half_plus_one G nn F
  have j := radius_ge_half G nn ht.connected F
  omega

#print axioms normalized1763
end ClawFreeTree
