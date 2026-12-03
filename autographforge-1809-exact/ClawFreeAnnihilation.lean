import ExactPathTotal
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace ClawFreeAnnihilation
open Finset SimpleGraph ClawFreeTree CompleteCycle
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def Annihilating {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  (∑ v∈S,G.degree v)≤G.edgeFinset.card

noncomputable def annihilation {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sSup {k|∃ S : Finset V,Annihilating G S ∧ S.card=k}

private theorem interior_degree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (F : pathGraph n ≃g G) (x : Fin n) (pos : 0<x.val) (high : x.val+1<n) :
    2≤G.degree (F x) := by
  classical
  let a : Fin n := ⟨x.val-1,by have := x.isLt; omega⟩
  let b : Fin n := ⟨x.val+1,high⟩
  have xa : G.Adj (F x) (F a) := F.map_rel_iff.mpr (pathGraph_adj.mpr (.inr (by dsimp [a]; omega)))
  have xb : G.Adj (F x) (F b) := F.map_rel_iff.mpr (pathGraph_adj.mpr (.inl rfl))
  have ne : F a≠F b := by
    intro e
    have e' := congrArg Fin.val (F.injective e)
    change x.val-1=x.val+1 at e'
    omega
  have sub : ({F a,F b}:Finset V)⊆G.neighborFinset (F x) := by
    intro p hp
    apply (G.mem_neighborFinset _ _).mpr
    rcases (by simpa using hp : p=F a ∨ p=F b) with e|e
    · exact e.symm ▸ xa
    · exact e.symm ▸ xb
  have q := card_le_card sub
  rwa [card_pair ne,card_neighborFinset_eq_degree] at q

theorem path_annihilation_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hn : 2≤n)
    (tree : G.IsTree) (F : pathGraph n ≃g G) : annihilation G≤(n+1)/2 := by
  classical
  have card : Fintype.card V=n := (Fintype.card_congr F.toEquiv).symm.trans (Fintype.card_fin n)
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨n-1,by omega⟩
  have degree (x : V) : 2≤G.degree x+(if x=F a then 1 else 0)+(if x=F b then 1 else 0) := by
    have z := tree.connected.preconnected.degree_pos_of_nontrivial x
    by_cases p : x=F a
    · simp [p]; split <;> omega
    by_cases p' : x=F b
    · simp [p,p']; omega
    · obtain ⟨u,rfl⟩ := F.surjective x
      have ne : u≠a := fun e=>p (congrArg F e)
      have ne' : u≠b := fun e=>p' (congrArg F e)
      have h : 0<u.val := by
        by_contra! h
        exact ne (Fin.ext (by change u.val=0; omega))
      have k : u.val+1<n := by
        by_contra! k
        have := u.isLt
        exact ne' (Fin.ext (by change u.val=n-1; omega))
      have j := interior_degree G F u h k
      omega
  let T : Set ℕ := {k|∃ S : Finset V,Annihilating G S ∧ S.card=k}
  apply csSup_le (show T.Nonempty from ⟨0,∅,by simp [Annihilating],rfl⟩)
  rintro _ ⟨S,h,rfl⟩
  have le : (∑ v∈S,(2:ℕ)) ≤ ∑ v∈S,(G.degree v+(if v=F a then 1 else 0)+(if v=F b then 1 else 0)) :=
    sum_le_sum fun v _=>degree v
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,sum_add_distrib] at le
  have x (u : V) : (∑ v∈S,if v=u then 1 else 0)≤1 := by
    rw [←sum_filter,sum_const,Nat.nsmul_eq_mul,mul_one]
    exact (card_le_card (show S.filter (fun v=>v=u)⊆{u} from
      fun v hv=>mem_singleton.mpr (mem_filter.mp hv).2)).trans (by simp)
  have u := x (F a)
  have v := x (F b)
  have edges := tree.card_edgeFinset
  change (∑ v∈S,G.degree v)≤G.edgeFinset.card at h
  rw [card] at edges
  omega

theorem row1809 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2≤Fintype.card V)
    (tree : G.IsTree) (cl : ClawFreeTree.ClawFree G) : annihilation G≤totalNumber G := by
  obtain ⟨n,len,⟨F⟩⟩ := claw_free_tree_path G tree cl
  have a := path_annihilation_bound G (by omega) tree F
  rw [len] at a
  rw [exact_claw_free_tree_total G hn tree cl]
  split <;> omega

#print axioms row1809
end ClawFreeAnnihilation
