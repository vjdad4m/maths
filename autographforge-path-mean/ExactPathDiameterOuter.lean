import ExactPathMean
import RegularTwoOuter
import Mathlib.Combinatorics.SimpleGraph.Diam

namespace ExactPathDiameterOuter
open Finset SimpleGraph ExactPathMean CompleteCycle OuterDiameter ClawFreeTree
open private D distance_exact from ExactPathMean
open private neighbors_cap from ExactPathTotal
set_option maxHeartbeats 1700000
set_option linter.unusedSimpArgs false

private instance (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun a b=>decidable_of_iff (a.val+1=b.val ∨ b.val+1=a.val) pathGraph_adj.symm

private theorem dist_transported {V : Type*} (G : SimpleGraph V) {n : ℕ}
    (F : pathGraph n ≃g G) (a b : Fin n) :
    G.dist (F a) (F b)= (a.val-b.val)+(b.val-a.val) := by
  have h := distance_exact a b
  rw [←iso_dist F a b] at h
  change (G.dist (F a) (F b) : ℤ) = ((a.val-b.val : ℕ) : ℤ) + ((b.val-a.val : ℕ) : ℤ) at h
  exact_mod_cast h

theorem diameter_path_iso {V : Type*} [Fintype V] (G : SimpleGraph V) {n : ℕ}
    (hn : 2≤n) (F : pathGraph n ≃g G) (conn : G.Connected) : G.diam=n-1 := by
  let _ : Nonempty V := conn.nonempty
  have cap (x y : V) : G.dist x y≤n-1 := by
    obtain ⟨a,rfl⟩ := F.surjective x
    obtain ⟨b,rfl⟩ := F.surjective y
    rw [dist_transported G F]
    have := a.isLt
    have := b.isLt
    omega
  obtain ⟨x,y,d⟩ := G.exists_dist_eq_diam
  have up := cap x y
  rw [d] at up
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨n-1,by omega⟩
  have e : G.dist (F a) (F b)=n-1 := by rw [dist_transported G F]; simp [a,b]
  have low : n-1≤G.diam := e ▸ G.dist_le_diam (G.connected_iff_ediam_ne_top.mp conn)
  exact le_antisymm up low

theorem row1613 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2≤Fintype.card V)
    (tree : G.IsTree) (claw : ClawFreeTree.ClawFree G) :
    meanDistance G=((G.diam:ℚ)+2)/3 := by
  obtain ⟨n,len,⟨F⟩⟩ := claw_free_tree_path G tree claw
  rw [←meanDistance_iso F,mean_path (n+1) (by omega),
    diameter_path_iso G (by omega) F tree.connected]
  simp; ring

private theorem singleton_outer {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {a b : V} (ab : G.Adj a b) :
    OuterDominates G (univ.erase a) := by
  have outside (x : V) : x∉(univ : Finset V).erase a ↔ x=a := by simp
  constructor
  · intro x hx
    have e := (outside x).mp hx
    subst x
    exact ⟨b,mem_erase.mpr ⟨ab.ne.symm,mem_univ _⟩,ab⟩
  · let R : Set V := {x|x∉(univ : Finset V).erase a}
    let H := G.induce R
    let root : R := ⟨a,(outside a).mpr rfl⟩
    let _ : Nonempty R := ⟨root⟩
    change H.Connected
    refine ⟨fun x y=>?_⟩
    have e : x=y := Subtype.ext (((outside x.val).mp x.prop).trans ((outside y.val).mp y.prop).symm)
    exact e ▸ Reachable.refl (G:=H) x

private theorem outer_lower_path {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hn : 2≤n)
    (F : pathGraph n ≃g G) : n-2≤gamma G := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have edge : G.Adj (F a) (F b) := F.map_rel_iff.mpr (pathGraph_adj.mpr (.inl rfl))
  let S := (univ : Finset V).erase (F a)
  have w : {k|∃ T : Finset V,OuterDominates G T ∧ T.card=k}.Nonempty :=
    ⟨S.card,S,singleton_outer G edge,rfl⟩
  obtain ⟨T,t,card⟩ := Nat.sInf_mem w
  change T.card=gamma G at card
  have p := outer_lower G (fun v=>by
    obtain ⟨i,rfl⟩ := F.surjective v
    rw [F.degree_eq]
    exact neighbors_cap i) t
  have eq := Fintype.card_congr F.toEquiv
  rw [Fintype.card_fin] at eq
  omega

theorem row1848 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2≤Fintype.card V)
    (tree : G.IsTree) (claw : ClawFreeTree.ClawFree G) :
    3*meanDistance G-3≤(gamma G:ℚ) := by
  obtain ⟨n,len,⟨F⟩⟩ := claw_free_tree_path G tree claw
  have low := outer_lower_path G (by omega) F
  rw [←meanDistance_iso F,mean_path _ (by omega)]
  have ll : (((n+1:ℕ):ℚ)-2)≤(gamma G:ℚ) := by
    have e : n+1≤gamma G+2 := by omega
    have w : ((n+1:ℕ):ℚ)≤(gamma G:ℚ)+2 := by exact_mod_cast e
    linarith
  linarith

#print axioms row1613
#print axioms row1848
end ExactPathDiameterOuter
