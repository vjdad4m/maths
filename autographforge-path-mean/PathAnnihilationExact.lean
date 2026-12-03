import PathSubtotalAndCover
import PathCliqueBurningRows

open SimpleGraph Finset ClawFreeTree ClawFreeAnnihilation ClawFreeDegreeCoverBound
open scoped BigOperators
open private card_graph from PathSubtotalAndCover
open private neighbors_cap from ExactPathTotal

namespace PathAnnihilationExact
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem first_degree {n : ℕ} (F : pathGraph n ≃g G) (hn : 2≤n) :
    G.degree (F ⟨0,by omega⟩)=1 := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  rw [F.degree_eq,←card_neighborFinset_eq_degree]
  have eq : (pathGraph n).neighborFinset a={b} := by
    ext v
    rw [mem_neighborFinset,mem_singleton,pathGraph_adj]
    change (0+1=v.val ∨ v.val+1=0) ↔ v=b
    exact ⟨fun h=>Fin.ext (by change v.val=1; omega),fun h=>by subst v; exact Or.inl rfl⟩
  change ((pathGraph n).neighborFinset a).card=1
  rw [eq,card_singleton]

private theorem last_degree {n : ℕ} (F : pathGraph n ≃g G) (hn : 2≤n) :
    G.degree (F ⟨n-1,by omega⟩)=1 := by
  let a : Fin n := ⟨n-1,by omega⟩
  let b : Fin n := ⟨n-2,by omega⟩
  rw [F.degree_eq,←card_neighborFinset_eq_degree]
  have eq : (pathGraph n).neighborFinset a={b} := by
    ext v
    rw [mem_neighborFinset,mem_singleton,pathGraph_adj]
    change (n-1+1=v.val ∨ v.val+1=n-1) ↔ v=b
    have z := v.isLt
    refine ⟨fun h=>Fin.ext (by change v.val=n-2; omega),fun h=>?_⟩
    exact Or.inr (by rw [h]; change n-2+1=n-1; omega)
  change ((pathGraph n).neighborFinset a).card=1
  rw [eq,card_singleton]

theorem exact_annihilation {n : ℕ} (hn : 2≤n) (tree : G.IsTree) (F : pathGraph n ≃g G) :
    annihilation G=(n+1)/2 := by
  classical
  apply le_antisymm (path_annihilation_bound G hn tree F)
  have nv := card_graph G F
  have ed := tree.card_edgeFinset
  rw [nv] at ed
  let a := F ⟨0,by omega⟩
  let b := F ⟨n-1,by omega⟩
  have da : G.degree a=1 := first_degree G F hn
  have db : G.degree b=1 := last_degree G F hn
  have exist : ∃ S : Finset V,S.card=(n+1)/2 ∧ Annihilating G S := by
    by_cases two : n=2
    · refine ⟨{a},by rw [card_singleton,two],?_⟩
      unfold Annihilating
      rw [sum_singleton,da]
      omega
    have ab : a≠b := by
      intro h
      have e := congrArg Fin.val (F.injective h)
      change 0=n-1 at e
      omega
    let S : Finset V := {a,b}
    have sc : S.card=2 := card_pair ab
    have tc : ((univ : Finset V)\S).card=n-2 := by
      rw [card_sdiff_of_subset (subset_univ _),sc,card_univ,nv]
    have cap : (n+1)/2-2≤((univ : Finset V)\S).card := by omega
    obtain ⟨T,ts,sz⟩ := exists_subset_card_eq cap
    have dsj : Disjoint S T := Finset.disjoint_left.mpr fun x xs xt=>(mem_sdiff.mp (ts xt)).2 xs
    have deg (x : V) : G.degree x≤2 := by
      obtain ⟨i,rfl⟩ := F.surjective x
      rw [F.degree_eq]
      exact neighbors_cap i
    have up : (∑ v∈T,G.degree v)≤∑ _v∈T,(2:ℕ) :=
      sum_le_sum (fun v _=>deg v)
    rw [sum_const,Nat.nsmul_eq_mul,sz] at up
    refine ⟨S∪T,by rw [card_union_of_disjoint dsj,sc,sz]; omega,?_⟩
    have small : (∑ v∈S,G.degree v)=2 := by simp [S,ab,da,db]
    unfold Annihilating
    rw [sum_union dsj,small]
    omega
  obtain ⟨S,sc,hs⟩ := exist
  have bdd : BddAbove {k : ℕ | ∃ T : Finset V,Annihilating G T ∧ T.card=k} := by
    refine ⟨Fintype.card V,?_⟩
    rintro j ⟨T,_,rfl⟩
    exact card_le_univ T
  exact le_csSup bdd ⟨S,hs,sc⟩

theorem exact_three_equalities (hn : 2≤Fintype.card V) (tree : G.IsTree)
    (cl : ClawFreeTree.ClawFree G) :
    annihilation G=edgeCover G ∧ annihilation G=G.indepNum ∧
    PathCliqueBurningRows.cliqueCover G=annihilation G := by
  obtain ⟨n,len,⟨F⟩⟩ := claw_free_tree_path G tree cl
  have c : ClawFreeRemovableEdge.ClawFree G := by
    intro v a b d va vb vd ab ad bd na nb nd
    rcases cl v a b d va vb vd ab ad bd with h|h|h
    · exact na h
    · exact nb h
    · exact nd h
  rw [exact_annihilation G (by omega) tree F,exact_edge_cover G hn tree.connected c,
    PathTriameterExact.independence_iso_exact G F,PathCliqueBurningRows.exact_clique_cover F,←len]
  exact ⟨rfl,rfl,rfl⟩

#print axioms exact_annihilation
#print axioms exact_three_equalities
end PathAnnihilationExact
