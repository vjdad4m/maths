import StarCographIso
import TriangleFreeTriameter
import Mathlib.Data.Fin.VecNotation

namespace MaximumMatchingAugment.CographTriameterDegree
open SimpleGraph Finset
set_option maxHeartbeats 600000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem three_neighbors {x a b c : V} (xa : G.Adj x a) (xb : G.Adj x b)
    (xc : G.Adj x c) (ab : a≠b) (ac : a≠c) (bc : b≠c) : 3≤G.maxDegree := by
  have sub : ({a,b,c}:Finset V)⊆G.neighborFinset x := by
    intro v hv
    rcases (show v=a ∨ v=b ∨ v=c by simpa using hv) with rfl|rfl|rfl
    · exact (G.mem_neighborFinset _ _).mpr xa
    · exact (G.mem_neighborFinset _ _).mpr xb
    · exact (G.mem_neighborFinset _ _).mpr xc
  have cap := (card_le_card sub).trans
    ((G.card_neighborFinset_eq_degree x).symm ▸ G.degree_le_maxDegree x)
  simpa [ab,ac,bc] using cap

private theorem two_neighbors {x a b : V} (xa : G.Adj x a) (xb : G.Adj x b)
    (ab : a≠b) : 2≤G.maxDegree := by
  have sub : ({a,b}:Finset V)⊆G.neighborFinset x := by
    intro v hv
    rcases (show v=a ∨ v=b by simpa using hv) with rfl|rfl
    · exact (G.mem_neighborFinset _ _).mpr xa
    · exact (G.mem_neighborFinset _ _).mpr xb
  have cap := (card_le_card sub).trans
    ((G.card_neighborFinset_eq_degree x).symm ▸ G.degree_le_maxDegree x)
  simpa [ab] using cap

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem common_neighbor {x y : V} (conn : G.Connected) (cap : G.diam≤2)
    (ne : x≠y) (non : ¬G.Adj x y) : ∃ w,G.Adj x w ∧ G.Adj y w := by
  let _ : Nonempty V := conn.nonempty
  have c := G.dist_le_diam (connected_iff_ediam_ne_top.mp conn) (u:=x) (v:=y)
  have p := conn.pos_dist_of_ne ne
  have n : G.dist x y≠1 := fun e=>non (dist_eq_one_iff_adj.mp e)
  have d : G.dist x y=2 := by omega
  obtain ⟨P,hP⟩ := conn.exists_walk_length_eq_dist x y
  rw [d] at hP
  cases P with
  | nil => simp at hP
  | @cons _ w _ a q =>
    cases q with
    | nil => simp at hP
    | @cons _ r _ b t =>
      cases t with
      | nil => exact ⟨w,a,b.symm⟩
      | cons e t => simp at hP

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem induce_P4 {u v w z : V}
    (uv : G.Adj u v) (vw : G.Adj v w) (wz : G.Adj w z)
    (uw : ¬G.Adj u w) (uz : ¬G.Adj u z) (vz : ¬G.Adj v z)
    (uwn : u≠w) (uzn : u≠z) (vzn : v≠z) : ¬StarCographIso.P4Free G := by
  let f : Fin 4 → V := ![u,v,w,z]
  have uvn := uv.ne
  have vwn := vw.ne
  have wzn := wz.ne
  have inject : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp [f,uvn,uwn,uzn,vwn,vzn,wzn,
      Ne.symm uvn,Ne.symm uwn,Ne.symm uzn,Ne.symm vwn,Ne.symm vzn,Ne.symm wzn] at e ⊢
  intro h
  refine h ⟨⟨f,inject⟩,fun i j=>?_⟩
  have wu : ¬G.Adj w u := fun h=>uw h.symm
  have zu : ¬G.Adj z u := fun h=>uz h.symm
  have zv : ¬G.Adj z v := fun h=>vz h.symm
  change G.Adj (f i) (f j) ↔ _
  fin_cases i <;> fin_cases j <;>
    simp [f,pathGraph_adj,uv,vw,wz,uv.symm,vw.symm,wz.symm,uw,uz,vz,wu,zu,zv]

private theorem lack_two_nonadjacent (conn : G.Connected) (p4 : StarCographIso.P4Free G)
    (small : G.maxDegree≤2) {x y z : V} (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (ny : ¬G.Adj x y) (nz : ¬G.Adj x z) : False := by
  have cap := StarCographIso.diameter_le_two conn p4
  obtain ⟨p,xp,yp⟩ := common_neighbor G conn cap xy ny
  obtain ⟨q,xq,zq⟩ := common_neighbor G conn cap xz nz
  have pq : p≠q := by
    intro e
    subst q
    have d := three_neighbors G xp.symm yp.symm zq.symm xy xz yz
    omega
  have yq : y≠q := fun e=>ny (e.symm ▸ xq)
  have pz : p≠z := fun e=>nz (e ▸ xp)
  have ypnon : ¬G.Adj y q := by
    intro h
    have b := three_neighbors G xq.symm zq.symm h.symm xz xy yz.symm
    omega
  have pqnon : ¬G.Adj p q := by
    intro h
    have b := three_neighbors G xp.symm yp.symm h xy xq.ne yq
    omega
  exact induce_P4 G yp xp.symm xq (fun h=>ny h.symm) ypnon pqnon xy.symm yq pq p4

theorem triameter_le_twice_degree (conn : G.Connected) (p4 : StarCographIso.P4Free G) :
    TriangleFreeTriameter.triameter G≤2*G.maxDegree := by
  let _ : Nonempty V := conn.nonempty
  have hconn := connected_iff_ediam_ne_top.mp conn
  have cap := StarCographIso.diameter_le_two conn p4
  have up (a b : V) : G.dist a b≤2 := (G.dist_le_diam hconn).trans cap
  simp only [TriangleFreeTriameter.triameter,Finset.sup_le_iff]
  intro a _ b hb c hc
  have ab := (ne_of_mem_erase hb).symm
  have ac := (ne_of_mem_erase (mem_of_mem_erase hc)).symm
  have bc := (ne_of_mem_erase hc).symm
  have x := up a b
  have y := up a c
  have z := up b c
  by_cases big : 3≤G.maxDegree
  · omega
  have small : G.maxDegree≤2 := by omega
  by_cases tiny : G.maxDegree≤1
  · have all {u v : V} (uv : u≠v) : G.Adj u v := by
      by_contra n
      obtain ⟨w,a,b⟩ := common_neighbor G conn cap uv n
      have b := two_neighbors G a.symm b.symm uv
      omega
    have d := two_neighbors G (all ab) (all ac) bc
    omega
  by_cases e : G.Adj a b
  · rw [dist_eq_one_iff_adj.mpr e]
    by_cases q : G.Adj a c
    · rw [dist_eq_one_iff_adj.mpr q]; omega
    · have r : G.Adj b c := Classical.byContradiction fun n=>
        lack_two_nonadjacent G conn p4 small ac.symm bc.symm ab (fun h=>q h.symm) (fun h=>n h.symm)
      rw [dist_eq_one_iff_adj.mpr r]
      omega
  · have q : G.Adj a c := Classical.byContradiction fun n=>
      lack_two_nonadjacent G conn p4 small ab ac bc e n
    have r : G.Adj b c := Classical.byContradiction fun n=>
      lack_two_nonadjacent G conn p4 small ab.symm bc ac (fun h=>e h.symm) n
    rw [dist_eq_one_iff_adj.mpr q,dist_eq_one_iff_adj.mpr r]
    omega

theorem row5115 (conn : G.Connected) (h : 2*G.maxDegree<TriangleFreeTriameter.triameter G) :
    ¬StarCographIso.P4Free G := fun c=>not_lt_of_ge (triameter_le_twice_degree G conn c) h

#print axioms row5115
end MaximumMatchingAugment.CographTriameterDegree
