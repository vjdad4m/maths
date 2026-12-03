import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Tactic

namespace TreeDiameterMidpoint
open SimpleGraph Finset
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000

private theorem metric_take_length {U : Type*} {J : SimpleGraph U} {x y : U}
    (w : J.Walk x y) (i : Nat) : (w.take i).length=min i w.length := by
  induction w generalizing i with
  | nil => simp [SimpleGraph.Walk.take]
  | cons e w ih =>
    cases i with
    | zero => simp [SimpleGraph.Walk.take]
    | succ n =>
      simp [SimpleGraph.Walk.take,ih,←Nat.succ_min_succ]

private theorem metric_drop_length {U : Type*} {J : SimpleGraph U} {x y : U}
    (w : J.Walk x y) (i : Nat) : (w.drop i).length=w.length-i := by
  induction w generalizing i with
  | nil => simp [SimpleGraph.Walk.drop]
  | cons e w ih =>
    cases i with
    | zero => simp [SimpleGraph.Walk.drop]
    | succ n => simp [SimpleGraph.Walk.drop,ih]

private theorem metric_geodesic_rank {U : Type*} {J : SimpleGraph U} (hc : J.Connected) {x y : U}
    (w : J.Walk x y) (minw : w.length=J.dist x y) (i : Nat) (il : i≤w.length) :
    J.dist x (w.getVert i)=i := by
  have a := J.dist_le (w.take i)
  have b := J.dist_le (w.drop i)
  rw [metric_take_length,min_eq_left il] at a
  rw [metric_drop_length] at b
  have c := hc.dist_triangle (u:=x) (v:=w.getVert i) (w:=y)
  omega

private theorem metric_drop_getVert {U : Type*} {J : SimpleGraph U} {x y : U}
    (w : J.Walk x y) (i j : Nat) : (w.drop i).getVert j=w.getVert (i+j) := by
  induction w generalizing i with
  | nil => simp [SimpleGraph.Walk.drop]
  | cons e w ih =>
    cases i with
    | zero => simp [SimpleGraph.Walk.drop]
    | succ n => simp [SimpleGraph.Walk.drop,ih,Nat.succ_add]

private theorem metric_getVert_diff_bound {U : Type*} {J : SimpleGraph U} {x y : U}
    (w : J.Walk x y) (i j : Nat) (hij : i≤j) (hj : j≤w.length) :
    J.dist (w.getVert i) (w.getVert j)≤j-i := by
  have e : (w.drop i).getVert (j-i)=w.getVert j := by
    rw [metric_drop_getVert,Nat.add_sub_of_le hij]
  have h := J.dist_le ((w.drop i).take (j-i))
  rw [metric_take_length,metric_drop_length] at h
  have hh : min (j-i) (w.length-i)=j-i := min_eq_left (by omega)
  rwa [hh,e] at h

private theorem metric_unique_path_length {U : Type*} {J : SimpleGraph U}
    (tr : J.IsTree) {x y : U} (w : J.Walk x y) (wp : w.IsPath) :
    w.length = J.dist x y := by
  obtain ⟨a,ap,al⟩ := tr.1.exists_path_of_dist x y
  obtain ⟨q,qp,qu⟩ := tr.existsUnique_path x y
  have eq : w=a := (qu w wp).trans (qu a ap).symm
  rw [eq,al]

private theorem metric_append_isPath_of_only_intersect {U : Type*} {J : SimpleGraph U}
    {x z y : U} (u : J.Walk x z) (v : J.Walk z y)
    (up : u.IsPath) (vp : v.IsPath)
    (inter : ∀ w∈u.support,w∈v.support→w=z) : (u.append v).IsPath := by
  rw [Walk.isPath_def,Walk.support_append,List.nodup_append]
  have hu := (Walk.isPath_def _).mp up
  have hv := (Walk.isPath_def _).mp vp
  rw [←v.cons_tail_support,List.nodup_cons] at hv
  refine ⟨hu,hv.2,?_⟩
  intro a au b av ab
  subst b
  have az := inter a au (List.mem_of_mem_tail av)
  exact hv.1 (az ▸ av)

theorem diameter_midpoint {U : Type*} [Fintype U] [DecidableEq U]
    {J : SimpleGraph U} (tr : J.IsTree) :
    ∃ c : U,∀ x,J.dist c x≤(J.diam+1)/2 := by
  classical
  let _ := tr.1.nonempty
  obtain ⟨a,b,diam⟩ := J.exists_dist_eq_diam
  have topD (x y : U) : J.dist x y≤J.dist a b := by
    rw [diam]
    exact J.dist_le_diam (J.connected_iff_ediam_ne_top.mp tr.1)
  obtain ⟨P,pp,pL⟩ := tr.1.exists_path_of_dist a b
  let d := P.length
  let m := d/2
  have md : m≤d := Nat.div_le_self _ _
  let c := P.getVert m
  refine ⟨c,fun x=>?_⟩
  obtain ⟨W,wp,wl⟩ := tr.1.exists_path_of_dist x a
  have meet : {z∈P.support.toFinset | z∈W.support}.Nonempty :=
    ⟨a,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr P.start_mem_support,W.end_mem_support⟩⟩
  obtain ⟨z,zP,zW,first⟩ := W.exists_mem_support_forall_mem_support_imp_eq P.support.toFinset meet
  have zp : z∈P.support := List.mem_toFinset.mp zP
  let u := W.takeUntil z zW
  let v1 := (P.takeUntil z zp).reverse
  let v2 := P.dropUntil z zp
  have up : u.IsPath := wp.takeUntil zW
  have v1p : v1.IsPath := (pp.takeUntil zp).reverse
  have v2p : v2.IsPath := pp.dropUntil zp
  have v1sub : v1.support⊆P.support := by
    intro t tm
    exact P.support_takeUntil_subset_support zp (by simpa [v1,Walk.support_reverse] using tm)
  have v2sub : v2.support⊆P.support := P.support_dropUntil_subset_support zp
  have p1 : (u.append v1).IsPath := metric_append_isPath_of_only_intersect u v1 up v1p
    (fun t tu tv=>first t (List.mem_toFinset.mpr (v1sub tv)) tu)
  have p2 : (u.append v2).IsPath := metric_append_isPath_of_only_intersect u v2 up v2p
    (fun t tu tv=>first t (List.mem_toFinset.mpr (v2sub tv)) tu)
  have l1 := metric_unique_path_length tr _ p1
  have l2 := metric_unique_path_length tr _ p2
  rw [Walk.length_append] at l1 l2
  have da := topD x a
  have db := topD x b
  obtain ⟨j,zj,jl⟩ := Walk.mem_support_iff_exists_getVert.mp zp
  have rank := metric_geodesic_rank tr.1 P pL j jl
  have v1len : v1.length=j := by
    have q := metric_unique_path_length tr (P.takeUntil z zp) (pp.takeUntil zp)
    change (P.takeUntil z zp).reverse.length=j
    rw [Walk.length_reverse]
    exact q.trans ((congrArg (J.dist a) zj).symm.trans rank)
  have v2len : v2.length+j=d := by
    have total := congrArg Walk.length (P.take_spec zp)
    rw [Walk.length_append] at total
    change (P.takeUntil z zp).length+v2.length=d at total
    have el : (P.takeUntil z zp).length=j := by simpa [v1] using v1len
    omega
  have ac : J.dist x z≤u.length := J.dist_le u
  have tri := tr.1.dist_triangle (u:=c) (v:=z) (w:=x)
  rw [dist_comm (G:=J) (u:=z) (v:=x)] at tri
  change P.getVert j=z at zj
  have pd : d=J.diam := pL.trans diam
  by_cases mj : m≤j
  · have close := metric_getVert_diff_bound P m j mj jl
    change J.dist c (P.getVert j)≤j-m at close
    rw [zj] at close
    have hm : m=d/2 := rfl
    omega
  · have jm : j≤m := by omega
    have close := metric_getVert_diff_bound P j m jm md
    change J.dist (P.getVert j) c≤m-j at close
    rw [zj,dist_comm (G:=J) (u:=z) (v:=c)] at close
    have hm : m=d/2 := rfl
    omega


#print axioms diameter_midpoint
end TreeDiameterMidpoint
