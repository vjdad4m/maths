import PathTriameterExact
import ClawFreeAnnihilation
import ClawFreeDegreeCoverBound

open Finset SimpleGraph ClawFreeTree ClawFreeDegreeCoverBound ClawFreeAnnihilation
open scoped BigOperators
open private neighbors_cap from ExactPathTotal
open private interior_degree from ClawFreeAnnihilation

namespace PathSubtotalAndCover
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem card_graph {n : ℕ} (F : pathGraph n ≃g G) : Fintype.card V=n :=
  (Fintype.card_congr F.toEquiv).symm.trans (Fintype.card_fin n)

theorem subtotal_exact {n : ℕ} (hn : 2≤n) (conn : G.Connected) (F : pathGraph n ≃g G) :
    subtotal G=max 2 ((n+1)/2) := by
  classical
  have nv := card_graph G F
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have pos (v : V) : 0<G.degree v := conn.preconnected.degree_pos_of_nontrivial v
  have w := existence G pos
  have lb : (n+1)/2≤subtotal G := by
    obtain ⟨S,ds,cs⟩ := Nat.sInf_mem w
    change S.card=subtotal G at cs
    have up : (∑ v∈S,G.degree v)≤∑ _v∈S,(2:ℕ) := by
      apply sum_le_sum
      intro v _
      obtain ⟨i,rfl⟩ := F.surjective v
      rw [F.degree_eq]
      exact neighbors_cap i
    rw [sum_const,Nat.nsmul_eq_mul,cs] at up
    rw [nv] at ds
    omega
  have lb2 : 2≤subtotal G := two_le_subtotal G (by omega) w
  apply le_antisymm _ (max_le lb2 lb)
  by_cases lg : 4≤n
  · let a : Fin n := ⟨0,by omega⟩
    let b : Fin n := ⟨n-1,by omega⟩
    have ab : F a≠F b := by
      intro e
      have eq := congrArg Fin.val (F.injective e)
      change 0=n-1 at eq
      omega
    let I := (univ : Finset V)\{F a,F b}
    have ic : I.card=n-2 := by
      rw [card_sdiff_of_subset (subset_univ _),card_pair ab,card_univ,nv]
    have degree (x : V) (hx : x∈I) : 2≤G.degree x := by
      obtain ⟨v,rfl⟩ := F.surjective x
      have nos : F v∉({F a,F b} : Finset V) := (mem_sdiff.mp hx).2
      have neA : v≠a := fun e=>nos (by simp [e])
      have neB : v≠b := fun e=>nos (by simp [e])
      have up := v.isLt
      have p : 0<v.val := by
        by_contra z
        exact neA (Fin.ext (by change v.val=0; omega))
      have q : v.val+1<n := by
        by_contra z
        exact neB (Fin.ext (by change v.val=n-1; omega))
      exact interior_degree G F v p q
    have cap : (n+1)/2≤I.card := by omega
    obtain ⟨S,ss,sc⟩ := exists_subset_card_eq cap
    have hs : (∑ _v∈S,(2:ℕ))≤∑ v∈S,G.degree v :=
      sum_le_sum (fun v h=>degree v (ss h))
    rw [sum_const,Nat.nsmul_eq_mul,sc] at hs
    have upper : subtotal G≤(n+1)/2 := Nat.sInf_le ⟨S,by omega,sc⟩
    exact upper.trans (le_max_right _ _)
  · let a : Fin n := ⟨0,by omega⟩
    let b : Fin n := ⟨1,by omega⟩
    have ab : F a≠F b := by
      intro e
      have eq := congrArg Fin.val (F.injective e)
      change 0=1 at eq
      omega
    let S : Finset V := {F a,F b}
    have one := pos (F a)
    have two := pos (F b)
    have ds : n≤G.degree (F a)+G.degree (F b) := by
      by_cases ne : n=3
      · have h := interior_degree G F b (by change 0<1; decide) (by change 2<n; omega)
        omega
      · omega
    have sc : S.card=2 := card_pair ab
    have edgeSum : Fintype.card V≤∑ v∈S,G.degree v := by
      rw [nv,sum_insert (by simp [ab]),sum_singleton]
      exact ds
    have upper : subtotal G≤2 := Nat.sInf_le ⟨S,edgeSum,sc⟩
    exact upper.trans (le_max_left _ _)

theorem row1617 (hn : 2≤Fintype.card V) (tree : G.IsTree) (cl : ClawFreeTree.ClawFree G) :
    G.indepNum≤subtotal G := by
  obtain ⟨n,len,⟨F⟩⟩ := claw_free_tree_path G tree cl
  rw [PathTriameterExact.independence_iso_exact G F,subtotal_exact G (by omega) tree.connected F]
  exact le_max_right _ _

theorem row1618 (hn : 2≤Fintype.card V) (tree : G.IsTree) (cl : ClawFreeTree.ClawFree G) :
    annihilation G≤subtotal G := by
  obtain ⟨n,len,⟨F⟩⟩ := claw_free_tree_path G tree cl
  rw [subtotal_exact G (by omega) tree.connected F]
  exact (path_annihilation_bound G (by omega) tree F).trans (le_max_right _ _)

theorem row1920 (hn : 2≤Fintype.card V) (tree : G.IsTree) (cl : ClawFreeTree.ClawFree G) :
    2*(edgeCover G : ℤ)-2≤G.edgeFinset.card := by
  have cl' : ClawFreeRemovableEdge.ClawFree G := by
    intro v a b c va vb vc ab ac bc hab hac hbc
    rcases cl v a b c va vb vc ab ac bc with h|h|h
    · exact hab h
    · exact hac h
    · exact hbc h
  rw [exact_edge_cover G hn tree.connected cl']
  have e := tree.card_edgeFinset
  omega

#print axioms subtotal_exact
#print axioms row1617
#print axioms row1618
#print axioms row1920
end PathSubtotalAndCover
