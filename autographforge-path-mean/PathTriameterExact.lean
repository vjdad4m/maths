import ExactPathDiameterOuter
import PathSingleRainbow
import TriangleFreeTriameter

namespace PathTriameterExact
open Finset SimpleGraph ClawFreeTree PathSingleRainbow TriangleFreeTriameter
open private dist_transported from ExactPathDiameterOuter
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

private theorem tri_upper {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (F : pathGraph n ≃g G) :
    triameter G≤2*(n-1) := by
  unfold triameter
  apply Finset.sup_le
  intro a _
  apply Finset.sup_le
  intro b _
  apply Finset.sup_le
  intro c _
  obtain ⟨i,rfl⟩ := F.surjective a
  obtain ⟨j,rfl⟩ := F.surjective b
  obtain ⟨k,rfl⟩ := F.surjective c
  rw [dist_transported G F,dist_transported G F,dist_transported G F]
  have ai := i.isLt
  have bj := j.isLt
  have ck := k.isLt
  omega

theorem triameter_iso_exact {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hn : 3≤n) (F : pathGraph n ≃g G) :
    triameter G=2*(n-1) := by
  apply le_antisymm (tri_upper G F)
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨n-1,by omega⟩
  have ab : F a≠F b := fun e=>by
    have z := congrArg Fin.val (F.injective e)
    change 0=1 at z
    omega
  have ac : F a≠F c := fun e=>by
    have z := congrArg Fin.val (F.injective e)
    change 0=n-1 at z
    omega
  have bc : F b≠F c := fun e=>by
    have z := congrArg Fin.val (F.injective e)
    change 1=n-1 at z
    omega
  have le := le_triameter G ab ac bc
  rw [dist_transported G F,dist_transported G F,dist_transported G F] at le
  change 0-1+(1-0)+(1-(n-1)+((n-1)-1))+(0-(n-1)+((n-1)-0))≤triameter G at le
  omega

theorem independence_iso_exact {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (F : pathGraph n ≃g G) :
    G.indepNum=(n+1)/2 := by
  classical
  apply le_antisymm
  · obtain ⟨S,h⟩ := G.exists_isNIndepSet_indepNum
    let f (v : S) : Fin ((n+1)/2) := ⟨(F.symm v.val).val/2,by
      have b := (F.symm v.val).isLt
      omega⟩
    have inj : Function.Injective f := by
      intro a b eq
      apply Subtype.ext
      by_contra ne
      have m : (F.symm a.val).val/2=(F.symm b.val).val/2 := congrArg Fin.val eq
      have distinct : (F.symm a.val).val≠(F.symm b.val).val :=
        fun e=>ne (F.symm.injective (Fin.ext e))
      have uv : (F.symm a.val).val+1=(F.symm b.val).val ∨
          (F.symm b.val).val+1=(F.symm a.val).val := by omega
      have adr : G.Adj a.val b.val := by simpa using F.map_rel_iff.mpr (pathGraph_adj.mpr uv)
      exact h.isIndepSet a.prop b.prop ne adr
    have r := Fintype.card_le_of_injective f inj
    rw [Fintype.card_coe,Fintype.card_fin,h.card_eq] at r
    exact r
  · let f : Fin ((n+1)/2) ↪ V :=
      ⟨fun j=>F ⟨2*j.val,by have := j.isLt; omega⟩,fun a b e=>by
        have p : 2*a.val=2*b.val := congrArg Fin.val (F.injective e)
        exact Fin.ext (by omega)⟩
    let S := univ.map f
    have ind : G.IsIndepSet (S : Set V) := by
      intro a ha b hb _ e
      obtain ⟨i,_,rfl⟩ := mem_map.mp ha
      obtain ⟨j,_,rfl⟩ := mem_map.mp hb
      have x : (pathGraph n).Adj ⟨2*i.val,by have := i.isLt; omega⟩
          ⟨2*j.val,by have := j.isLt; omega⟩ := F.map_rel_iff.mp e
      have q := pathGraph_adj.mp x
      change 2*i.val+1=2*j.val ∨ 2*j.val+1=2*i.val at q
      omega
    have low := ind.card_le_indepNum
    simpa [S] using low

theorem row1902 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2≤Fintype.card V)
    (tree : G.IsTree) (claw : ClawFreeTree.ClawFree G) :
    4*G.indepNum-4≤triameter G := by
  obtain ⟨n,len,⟨F⟩⟩ := claw_free_tree_path G tree claw
  rw [independence_iso_exact G F]
  by_cases h : 3≤n+1
  · rw [triameter_iso_exact G h F]
    omega
  · have n1 : n=1 := by omega
    subst n
    simp

theorem row1626 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (tree : G.IsTree) (claw : ClawFreeTree.ClawFree G) :
    triameter G+2≤2*singleRainbowNumber G 3 := by
  obtain ⟨n,len,⟨F⟩⟩ := claw_free_tree_path G tree claw
  rw [exact_three G tree claw,←len]
  have k := tri_upper G F
  omega

#print axioms triameter_iso_exact
#print axioms independence_iso_exact
#print axioms row1902
#print axioms row1626
end PathTriameterExact
