import PathSineSpectrum
import PathSecondCosine
import PathTriameterExact

open Finset SimpleGraph Matrix PathSineSpectrum PathSecondCosine ClawFreeTree
open private interior_degree from ClawFreeAnnihilation
open scoped BigOperators

namespace PathSpectralRows
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

private instance (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun a b=>decidable_of_iff (a.val+1=b.val ∨ b.val+1=a.val) pathGraph_adj.symm

noncomputable def eigenSet (n : ℕ) : Finset ℝ :=
  univ.map ⟨eigen n,(eigen_anti n).injective⟩

theorem roots_set {n : ℕ} (hn : 2≤n) :
    ((pathGraph n).adjMatrix ℝ).charpoly.roots=(eigenSet n).val := by
  rw [PathSineSpectrum.charpoly hn]
  have e := Polynomial.roots_prod_X_sub_C (eigenSet n)
  unfold eigenSet at e
  rw [prod_map] at e
  exact e

theorem charpoly_iso {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (F : G ≃g H) : (G.adjMatrix ℝ).charpoly=(H.adjMatrix ℝ).charpoly := by
  have e : Matrix.reindex F.toEquiv F.toEquiv (G.adjMatrix ℝ)=H.adjMatrix ℝ := by
    ext a b
    have h : G.Adj (F.symm a) (F.symm b) ↔ H.Adj a b := F.symm.map_rel_iff
    simp only [Matrix.reindex_apply,Matrix.submatrix_apply,SimpleGraph.adjMatrix_apply]
    change (if G.Adj (F.symm a) (F.symm b) then (1:ℝ) else 0)=(if H.Adj a b then 1 else 0)
    simp only [h]
  rw [←e,Matrix.charpoly_reindex]

theorem eigen_zero_iff {n : ℕ} (j : Fin n) : eigen n j=0 ↔ 2*(j.val+1)=n+1 := by
  have dom : theta n j∈Set.Icc 0 Real.pi := ⟨(theta_pos n j).le,(theta_lt_pi n j).le⟩
  have pi : (0:ℝ)<Real.pi := Real.pi_pos
  have dom' : Real.pi/2∈Set.Icc 0 Real.pi := ⟨by linarith,by linarith⟩
  have d : (0:ℝ)<(n:ℝ)+1 := by positivity
  have trig : Real.cos (theta n j)=0 ↔ theta n j=Real.pi/2 := by
    rw [←Real.cos_pi_div_two]
    exact Real.strictAntiOn_cos.injOn.eq_iff dom dom'
  unfold eigen
  rw [mul_eq_zero,or_iff_right (by norm_num : (2:ℝ)≠0),trig]
  unfold theta
  rw [div_eq_iff d.ne']
  constructor
  · intro e
    have q : 2*((j.val:ℝ)+1)=(n:ℝ)+1 := by
      have z : (((2:ℝ)*(j.val+1))-((n:ℝ)+1))*Real.pi=0 := by nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right pi.ne')
    exact_mod_cast q
  · intro e
    have q : 2*((j.val:ℝ)+1)=(n:ℝ)+1 := by exact_mod_cast e
    nlinarith

theorem path_zero_root {n : ℕ} (hn : 2≤n) :
    ((pathGraph n).adjMatrix ℝ).charpoly.rootMultiplicity 0=(if n%2=1 then 1 else 0) := by
  classical
  rw [←Polynomial.count_roots,roots_set hn]
  by_cases one : n%2=1
  · rw [if_pos one]
    apply Multiset.count_eq_one_of_mem (eigenSet n).nodup
    let j : Fin n := ⟨n/2,by omega⟩
    have eq : eigen n j=0 := (eigen_zero_iff j).mpr (by change 2*(n/2+1)=n+1; omega)
    exact mem_map.mpr ⟨j,mem_univ _,eq⟩
  · rw [if_neg one]
    apply Multiset.count_eq_zero_of_notMem
    intro h
    change (0:ℝ)∈eigenSet n at h
    obtain ⟨j,_,e⟩ := mem_map.mp h
    have z := (eigen_zero_iff j).mp e
    omega

theorem path_sorted_roots {n : ℕ} (hn : 2≤n) :
    (((pathGraph n).adjMatrix ℝ).charpoly.roots.sort (·≥·))=List.ofFn (eigen n) := by
  classical
  rw [roots_set hn]
  have eq : (eigenSet n).val=((List.ofFn (eigen n) : List ℝ) : Multiset ℝ) := by
    unfold eigenSet
    rw [map_val,Finset.val_univ_fin,List.ofFn_eq_map,Multiset.map_coe]
    rfl
  rw [eq,Multiset.coe_sort]
  apply List.mergeSort_eq_self
  apply List.pairwise_ofFn.mpr
  intro i j h
  exact (eigen_anti n h).le

noncomputable def secondAdjacency {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ((G.adjMatrix ℝ).charpoly.roots.sort (·≥·)).getD 1 0

theorem second_iso {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hn : 2≤n) (F : pathGraph n ≃g G) :
    secondAdjacency G=second n := by
  unfold secondAdjacency
  rw [←charpoly_iso F,path_sorted_roots hn]
  rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos (by omega : 1<n)]
  norm_num [PathSineSpectrum.eigen,theta,second]

theorem row1897 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 2≤Fintype.card V) (tree : G.IsTree)
    (cl : ClawFreeTree.ClawFree G) :
    (G.adjMatrix ℝ).charpoly.rootMultiplicity 0+1≤G.maxDegree := by
  obtain ⟨n,len,⟨F⟩⟩ := claw_free_tree_path G tree cl
  rw [←charpoly_iso F,path_zero_root (by omega)]
  by_cases h : 3≤n+1
  · let a : Fin (n+1) := ⟨1,by omega⟩
    have w := interior_degree G F a (by change 0<1; decide) (by change 2<n+1; omega)
    have q := w.trans (G.degree_le_maxDegree (F a))
    split <;> omega
  · have e : n+1=2 := by omega
    rw [e]
    norm_num
    let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    let a : Fin (n+1) := ⟨0,by omega⟩
    exact (tree.connected.preconnected.degree_pos_of_nontrivial (F a)).trans_le (G.degree_le_maxDegree _)

theorem row2456 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 2≤Fintype.card V) (tree : G.IsTree)
    (cl : ClawFreeTree.ClawFree G) :
    secondAdjacency G≤(matchingNumber G:ℝ)/2 := by
  obtain ⟨n,len,⟨F⟩⟩ := claw_free_tree_path G tree cl
  rw [second_iso G (by omega) F,(exact_path_matching_cover G F).1]
  exact matching_bound (n+1) (by omega)

theorem row2464 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 2≤Fintype.card V) (tree : G.IsTree)
    (cl : ClawFreeTree.ClawFree G) :
    secondAdjacency G≤(TriangleFreeTriameter.triameter G:ℝ)/8 := by
  obtain ⟨n,len,⟨F⟩⟩ := claw_free_tree_path G tree cl
  rw [second_iso G (by omega) F]
  by_cases h : 3≤n+1
  · rw [PathTriameterExact.triameter_iso_exact G h F]
    have b := triameter_bound (n+1) h
    push_cast at b ⊢
    linarith
  · have e : n+1=2 := by omega
    rw [e]
    exact (cap_zero 2 (by decide) (by decide)).trans (by positivity)

#print axioms path_zero_root
#print axioms row1897
#print axioms row2456
#print axioms row2464
end PathSpectralRows
