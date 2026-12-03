import DiameterTwoOrder
import Mathlib.Combinatorics.SimpleGraph.Hasse

namespace MaximumMatchingAugment.CographOrderTriameter
open Finset SimpleGraph
open EulerianDiameter (triameter)
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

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

variable {U : Type*} [Fintype U] [DecidableEq U]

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

theorem row5276 (G : SimpleGraph U) (co : G.Connected) (h : Fintype.card U+2<triameter G) :
    ¬P4Free G := by
  intro cg
  exact (not_lt_of_ge (triameter_order_of_diam2 G co (diameter_le_two co cg))) h

#print axioms row5276
end MaximumMatchingAugment.CographOrderTriameter
