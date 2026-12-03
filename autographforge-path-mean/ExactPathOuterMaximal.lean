import ExactPathDiameterOuter
import PathMaximalSize

namespace ExactPathOuterMaximal
open Finset SimpleGraph ClawFreeTree OuterDiameter PathMaximalRoman
open private singleton_outer outer_lower_path from ExactPathDiameterOuter
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

private theorem pair_outer {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {a b c d : V} (ab : G.Adj a b) (ac : G.Adj a c) (bd : G.Adj b d)
    (cb : c≠b) (da : d≠a) : OuterDominates G (univ\{a,b}) := by
  let S : Finset V := univ\{a,b}
  have out (x : V) : x∉S ↔ x=a ∨ x=b := by simp [S]; tauto
  constructor
  · intro x e
    rcases (out x).mp e with q|q
    · subst x
      exact ⟨c,by simp [S,ac.ne.symm,cb],ac⟩
    · subst x
      exact ⟨d,by simp [S,bd.ne.symm,da],bd⟩
  · let R : Set V := {x|x∉S}
    let H := G.induce R
    let l : R := ⟨a,(out a).mpr (.inl rfl)⟩
    let r : R := ⟨b,(out b).mpr (.inr rfl)⟩
    let _ : Nonempty R := ⟨l⟩
    change H.Connected
    have edge : H.Adj l r := ab
    have reaches (x : R) : H.Reachable x l := by
      rcases (out x.val).mp x.prop with h|h
      · exact (show x=l from Subtype.ext h) ▸ .rfl
      · exact (show x=r from Subtype.ext h) ▸ edge.symm.reachable
    exact ⟨fun x y=>(reaches x).trans (reaches y).symm⟩

theorem exact_outer {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hn : 4≤n)
    (F : pathGraph n ≃g G) : gamma G=n-2 := by
  apply le_antisymm _ (outer_lower_path G (by omega) F)
  let a : Fin n := ⟨1,by omega⟩
  let b : Fin n := ⟨2,by omega⟩
  let c : Fin n := ⟨0,by omega⟩
  let d : Fin n := ⟨3,by omega⟩
  have ab : G.Adj (F a) (F b) := F.map_rel_iff.mpr (pathGraph_adj.mpr (.inl rfl))
  have ac : G.Adj (F a) (F c) := F.map_rel_iff.mpr (pathGraph_adj.mpr (.inr rfl))
  have bd : G.Adj (F b) (F d) := F.map_rel_iff.mpr (pathGraph_adj.mpr (.inl rfl))
  have cb : F c≠F b := fun e=>by
    have z := congrArg Fin.val (F.injective e)
    change 0=2 at z
    omega
  have da : F d≠F a := fun e=>by
    have z := congrArg Fin.val (F.injective e)
    change 3=1 at z
    omega
  have f := pair_outer G ab ac bd cb da
  have nn := Fintype.card_congr F.toEquiv
  rw [Fintype.card_fin] at nn
  have p : ((univ : Finset V)\{F a,F b}).card=n-2 := by
    rw [card_sdiff_of_subset (subset_univ _),card_pair ab.ne,card_univ,←nn]
  exact Nat.sInf_le ⟨_,f,p⟩

theorem row2087 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2≤Fintype.card V)
    (tree : G.IsTree) (claw : ClawFreeTree.ClawFree G) : gamma G+1≤3*minimumMaximal G := by
  obtain ⟨n,len,⟨F⟩⟩ := claw_free_tree_path G tree claw
  rw [PathMaximalSize.exact_value (by omega) F]
  by_cases h : 4≤n+1
  · rw [exact_outer G h F]
    omega
  · let a : Fin (n+1) := ⟨0,by omega⟩
    let b : Fin (n+1) := ⟨1,by omega⟩
    have edge : G.Adj (F a) (F b) := F.map_rel_iff.mpr (pathGraph_adj.mpr (.inl rfl))
    have z : gamma G≤((univ : Finset V).erase (F a)).card :=
      Nat.sInf_le ⟨_,singleton_outer G edge,rfl⟩
    rw [card_erase_of_mem (mem_univ _),card_univ,←len] at z
    omega

#print axioms exact_outer
#print axioms row2087
end ExactPathOuterMaximal
