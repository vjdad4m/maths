import PathResidueArithmetic
import PathAnnihilationExact
import PathRestrainedExact

open Finset SimpleGraph ClawFreeTree ChordalRestrained PathResidueArithmetic
open private first_degree last_degree from PathAnnihilationExact
open private neighbors_cap from ExactPathTotal
open private interior_degree from ClawFreeAnnihilation
open private card_graph from PathSubtotalAndCover

namespace PathResidueExact
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def degreeBag {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Multiset ℕ :=
  univ.val.map (fun v=>G.degree v)

noncomputable def residue {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (hh (degreeBag G)).getD 0

theorem path_degree_bag {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (hn : 2≤n) (F : pathGraph n ≃g G) :
    degreeBag G=bag (n-2) 2 0 := by
  have nv := card_graph G F
  let a := F ⟨0,by omega⟩
  let b := F ⟨n-1,by omega⟩
  have da : G.degree a=1 := first_degree G F hn
  have db : G.degree b=1 := last_degree G F hn
  have ab : a≠b := by
    intro h
    have e := congrArg Fin.val (F.injective h)
    change 0=n-1 at e
    omega
  let S := (univ : Finset V)\{a,b}
  have aS : a∉S := by simp [S]
  have bS : b∉S := by simp [S]
  have aB : a∉Finset.cons b S bS := by simp [ab,aS]
  have sc : S.card=n-2 := by
    rw [card_sdiff_of_subset (subset_univ _),card_pair ab,card_univ,nv]
  have eq : (univ : Finset V)=Finset.cons a (Finset.cons b S bS) aB := by
    ext v
    simp [S]
    tauto
  have mid (x : V) (hx : x∈S) : G.degree x=2 := by
    obtain ⟨v,rfl⟩ := F.surjective x
    have out := (mem_sdiff.mp hx).2
    have na : v.val≠0 := fun e=>out (show F v∈({a,b}:Finset V) from by
      have f : F v=a := congrArg F (Fin.ext e)
      simp [f])
    have nb : v.val≠n-1 := fun e=>out (show F v∈({a,b}:Finset V) from by
      have f : F v=b := congrArg F (Fin.ext e)
      simp [f])
    have vlt := v.isLt
    have hi : G.degree (F v)≤2 := by rw [F.degree_eq]; exact neighbors_cap v
    have lo := interior_degree G F v (by omega) (by omega)
    omega
  have midmap : S.val.map (fun v=>G.degree v)=Multiset.replicate (n-2) 2 := by
    rw [←sc]
    calc
      _ = S.val.map (fun _=>2) := Multiset.map_congr rfl (fun x hx=>mid x hx)
      _ = _ := Multiset.map_const' _ _
  rw [degreeBag,eq,cons_val,cons_val,Multiset.map_cons,Multiset.map_cons,da,db,midmap]
  simp only [bag,Multiset.replicate_zero,add_zero,←Multiset.singleton_add,Multiset.replicate_succ]
  ac_rfl

theorem residue_valid_exact {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (hn : 2≤n) (F : pathGraph n ≃g G) :
    hh (degreeBag G)=some (n/3+1) := by
  rw [path_degree_bag G hn F]
  have eq := hh_path_counts (n-2) 0 0
  simp only [Nat.zero_add,Nat.mul_zero] at eq
  rwa [Nat.sub_add_cancel hn] at eq

/-- Exact Havel–Hakimi residue; no invalid-step fallback is used. -/
theorem residue_exact {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (hn : 2≤n) (F : pathGraph n ≃g G) :
    residue G=n/3+1 := by
  rw [residue,residue_valid_exact G hn F]
  rfl

theorem row1820 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 2≤Fintype.card V) (tree : G.IsTree)
    (cl : ClawFreeTree.ClawFree G) : restrainedNum G≤residue G+1 := by
  obtain ⟨n,len,⟨F⟩⟩ := claw_free_tree_path G tree cl
  rw [residue_exact G (by omega) F,←PathRestrainedExact.restrained_iso F,PathRestrainedExact.restrained_path]
  omega

theorem row1820_equality {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 2≤Fintype.card V) (tree : G.IsTree)
    (cl : ClawFreeTree.ClawFree G) : restrainedNum G=residue G+1 ↔ (Fintype.card V)%3≠1 := by
  obtain ⟨n,len,⟨F⟩⟩ := claw_free_tree_path G tree cl
  rw [residue_exact G (by omega) F,←PathRestrainedExact.restrained_iso F,PathRestrainedExact.restrained_path,←len]
  omega

#print axioms residue_valid_exact
#print axioms row1820
#print axioms row1820_equality
end PathResidueExact
