import StarCoordinates
import TreeDiameterMidpoint
import ClawFreeTreePath

open Finset SimpleGraph StarCoordinates
open private metric_geodesic_rank from TreeDiameterMidpoint

namespace StarCographIso
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The cograph condition relevant here: no four vertices induce a path. -/
def P4Free (G : SimpleGraph U) : Prop :=
  ¬∃ f : Fin 4 ↪ U,∀ i j : Fin 4,G.Adj (f i) (f j) ↔ (pathGraph 4).Adj i j

theorem diameter_le_two {G : SimpleGraph U} (conn : G.Connected) (p4 : P4Free G) :
    G.diam≤2 := by
  classical
  let _ : Nonempty U := conn.nonempty
  by_contra! d
  obtain ⟨a,b,diam⟩ := G.exists_dist_eq_diam
  obtain ⟨P,path,short⟩ := conn.exists_path_of_dist a b
  have len : 3≤P.length := by omega
  let f (i : Fin 4) := P.getVert i.val
  have fin (i : Fin 4) : i.val≤P.length := by have := i.isLt; omega
  have inj : Function.Injective f := by
    intro i j e
    exact Fin.ext (path.getVert_injOn (fin i) (fin j) e)
  have rank (i : Fin 4) : G.dist a (f i)=i.val :=
    metric_geodesic_rank conn P short i.val (fin i)
  apply p4
  refine ⟨⟨f,inj⟩,fun i j=>?_⟩
  change G.Adj (f i) (f j) ↔ _
  rw [pathGraph_adj]
  constructor
  · intro h
    have u := conn.dist_triangle (u:=a) (v:=f i) (w:=f j)
    have v := conn.dist_triangle (u:=a) (v:=f j) (w:=f i)
    rw [rank,rank,dist_eq_one_iff_adj.mpr h] at u
    rw [rank,rank,dist_eq_one_iff_adj.mpr h.symm] at v
    have ne : i.val≠j.val := fun e=>h.ne (congrArg f (Fin.ext e))
    omega
  · rintro (e|e)
    · have q := P.adj_getVert_succ (i:=i.val) (by have := fin j; omega)
      rwa [e] at q
    · have q := P.adj_getVert_succ (i:=j.val) (by have := fin i; omega)
      rw [e] at q
      exact q.symm

theorem star_center {G : SimpleGraph U} (tree : G.IsTree) (p4 : P4Free G) :
    ∃ c : U,∀ a b,G.Adj a b ↔ (a=c ∧ b≠c) ∨ (b=c ∧ a≠c) := by
  classical
  obtain ⟨c,rc⟩ := TreeDiameterMidpoint.diameter_midpoint tree
  have diam := diameter_le_two tree.connected p4
  have universal (v : U) (h : v≠c) : G.Adj c v := by
    have u := rc v
    have neq : G.dist c v≠0 := by
      intro e
      exact h (tree.connected.dist_eq_zero_iff.mp e).symm
    exact dist_eq_one_iff_adj.mp (by omega)
  refine ⟨c,fun a b=>?_⟩
  constructor
  · intro ab
    by_cases ac : a=c
    · exact Or.inl ⟨ac,fun bc=>ab.ne (ac.trans bc.symm)⟩
    by_cases bc : b=c
    · exact Or.inr ⟨bc,ac⟩
    exact False.elim (ClawFreeTree.no_triangle G tree.isAcyclic (universal a ac) (universal b bc) ab)
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩)
    · exact universal _ h
    · exact (universal _ h).symm

noncomputable def rootedEquiv (c : U) (n : ℕ) (size : Fintype.card U=n+1) : Option (Fin n)≃U := by
  classical
  let L : Fin n≃{v : U // v≠c} := Fintype.equivOfCardEq (by
    have e : Fintype.card {v : U // v≠c}=Fintype.card U-1 := by
      rw [Fintype.card_subtype_compl]
      simp
    rw [Fintype.card_fin,e,size,Nat.add_sub_cancel])
  exact (Equiv.optionCongr L).trans (Equiv.optionSubtypeNe c)

theorem rooted_none (c : U) (n : ℕ) (size : Fintype.card U=n+1) :
    rootedEquiv c n size none=c := by simp [rootedEquiv]

theorem rooted_eq_center (c : U) (n : ℕ) (size : Fintype.card U=n+1) (v : Option (Fin n)) :
    rootedEquiv c n size v=c ↔ v=none := by
  rw [←rooted_none c n size]
  exact (rootedEquiv c n size).injective.eq_iff

noncomputable def starIso {G : SimpleGraph U} (m : ℕ) (size : Fintype.card U=m+2)
    {c : U} (adj : ∀ a b,G.Adj a b ↔ (a=c ∧ b≠c) ∨ (b=c ∧ a≠c)) :
    graph m ≃g G := by
  let E := rootedEquiv c (m+1) size
  refine ⟨E,fun {a b}=>?_⟩
  rw [adj,starGraph_adj]
  have ea : E a=c ↔ a=none := rooted_eq_center c (m+1) size a
  have eb : E b=c ↔ b=none := rooted_eq_center c (m+1) size b
  rw [ea,eb]
  cases a <;> cases b <;> simp [ea,eb]

theorem nontrivial_cograph_tree_iso {G : SimpleGraph U} (hn : 2≤Fintype.card U)
    (tr : G.IsTree) (p4 : P4Free G) :
    ∃ m : ℕ,Fintype.card U=m+2 ∧ Nonempty (graph m ≃g G) := by
  obtain ⟨c,ad⟩ := star_center tr p4
  let m := Fintype.card U-2
  have e : Fintype.card U=m+2 := by dsimp [m]; omega
  exact ⟨m,e,⟨starIso m e ad⟩⟩

#print axioms nontrivial_cograph_tree_iso
end StarCographIso
