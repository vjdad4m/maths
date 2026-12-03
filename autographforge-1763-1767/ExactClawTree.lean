import PathRadius
import ExactPathMatchingCover

namespace ClawFreeTree
open SimpleGraph Finset CompleteCycle
set_option linter.style.haveILetI false

private theorem path_dist_ordered {n : ℕ} (a b : Fin n) (ab : a.val≤b.val) :
    (pathGraph n).dist a b≤b.val-a.val := by
  letI : Nonempty (Fin n) := ⟨a⟩
  have conn : (pathGraph n).Connected := ⟨pathGraph_preconnected n⟩
  generalize h : b.val-a.val=t
  induction t generalizing b with
  | zero =>
    have e : a=b := Fin.ext (by omega)
    subst b
    simp
  | succ t ih =>
    have bl := b.isLt
    let c : Fin n := ⟨b.val-1,by omega⟩
    have cL : a.val≤c.val := by dsimp [c]; omega
    have e : c.val-a.val=t := by dsimp [c]; omega
    have h' := ih c cL e
    have adj : (pathGraph n).Adj c b := pathGraph_adj.mpr (Or.inl (by dsimp [c]; omega))
    have one := dist_eq_one_iff_adj.mpr adj
    have tri := conn.dist_triangle (u:=a) (v:=c) (w:=b)
    omega

theorem exact_path_radius {V : Type*} [Fintype V] (G : SimpleGraph V) {n : ℕ}
    (hn : 2≤n) (conn : G.Connected) (F : pathGraph n ≃g G) : radiusNat G=n/2 := by
  apply le_antisymm _ (radius_ge_half G hn conn F)
  let m : Fin n := ⟨(n-1)/2,by omega⟩
  have h : ∀ y,G.dist (F m) y≤n/2 := by
    intro y
    obtain ⟨y,rfl⟩ := F.surjective y
    rw [iso_dist F]
    by_cases ord : m.val≤y.val
    · have d := path_dist_ordered m y ord
      have hi := y.isLt
      exact d.trans (by change y.val-(n-1)/2≤n/2; omega)
    · rw [SimpleGraph.dist_comm]
      have d := path_dist_ordered y m (by omega)
      exact d.trans (by change (n-1)/2-y.val≤n/2; omega)
  exact Nat.sInf_le ⟨F m,h⟩

theorem exact_claw_free_tree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n2 : 2≤Fintype.card V) (tree : G.IsTree) (claw : ClawFree G) :
    totalNumber G=Fintype.card V/2+(if Fintype.card V%4=0 then 0 else 1) ∧
    radiusNat G=Fintype.card V/2 ∧ matchingNumber G=Fintype.card V/2 ∧
    coverNumber G=Fintype.card V/2 := by
  obtain ⟨n,size,⟨F⟩⟩ := claw_free_tree_path G tree claw
  have hm := exact_path_matching_cover G F
  have hr := exact_path_radius G (by omega) tree.connected F
  exact ⟨exact_claw_free_tree_total G n2 tree claw,size ▸ hr,size ▸ hm.1,size ▸ hm.2⟩

#print axioms exact_claw_free_tree
end ClawFreeTree
