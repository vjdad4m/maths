import BipartiteRegularLayers
import TriangleFreeTriameter
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace BipartiteRegularTriameter
open Finset SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

private theorem tight_radii (x y z : ℕ) (a : x+y>0) (b : x+z>0) (c : y+z>0) :
    ∃ i j k : ℕ,i+j<x+y ∧ i+k<x+z ∧ j+k<y+z ∧ i+j+k+2=x+y+z := by
  by_cases hy : y=0
  · exact ⟨x-1,y,z-1,by omega,by omega,by omega,by omega⟩
  by_cases hz : z=0
  · exact ⟨x-1,y-1,z,by omega,by omega,by omega,by omega⟩
  exact ⟨x,y-1,z-1,by omega,by omega,by omega,by omega⟩

private theorem walk_parity (c : V→Fin 2) (col : ∀ {x y},G.Adj x y→c x≠c y)
    {x y : V} (w : G.Walk x y) : ((c x).val+w.length)%2=(c y).val := by
  induction w with
  | nil =>
    rename_i u
    simpa only [Walk.length_nil,Nat.add_zero] using Nat.mod_eq_of_lt (c u).isLt
  | cons e w ih =>
    have s := opposite (col e)
    simp only [Walk.length_cons]
    omega

private theorem score_even (c : V→Fin 2) (col : ∀ {x y},G.Adj x y→c x≠c y)
    (conn : G.Connected) (a b d : V) : Even (G.dist a b+G.dist a d+G.dist b d) := by
  obtain ⟨p,pd⟩ := (conn a b).exists_walk_length_eq_dist
  obtain ⟨q,qd⟩ := (conn a d).exists_walk_length_eq_dist
  obtain ⟨r,rd⟩ := (conn b d).exists_walk_length_eq_dist
  have h := walk_parity G c col p
  have j := walk_parity G c col q
  have k := walk_parity G c col r
  rw [pd] at h
  rw [qd] at j
  rw [rd] at k
  refine ⟨(G.dist a b+G.dist a d+G.dist b d)/2,?_⟩
  omega

private theorem balls_separated (conn : G.Connected) (a b : V) (i j : ℕ)
    (sep : i+j<G.dist a b) : Disjoint (ball G a i) (ball G b j) := by
  apply Finset.disjoint_left.mpr
  intro w ax bx
  have ha : G.dist a w ≤ i := (mem_filter.mp ax).2
  have hb : G.dist b w ≤ j := (mem_filter.mp bx).2
  have tr := conn.dist_triangle (u:=a) (v:=w) (w:=b)
  rw [SimpleGraph.dist_comm (u:=w) (v:=b)] at tr
  omega

theorem any_triple_bound {d : ℕ} (hd : 0<d) (reg : ∀ x,G.degree x=d)
    (c : V→Fin 2) (col : ∀ {x y},G.Adj x y→c x≠c y) (conn : G.Connected)
    (a b e : V) (ab : a≠b) (ae : a≠e) (be : b≠e) :
    G.dist a b+G.dist a e+G.dist b e≤Fintype.card V := by
  let x := G.dist a b
  let y := G.dist a e
  let z := G.dist b e
  have a' : 0<x := conn.pos_dist_of_ne ab
  have b' : 0<y := conn.pos_dist_of_ne ae
  have c' : 0<z := conn.pos_dist_of_ne be
  have p : y≤x+z := conn.dist_triangle (u:=a) (v:=b) (w:=e)
  have q : x≤y+z := by
    have q := conn.dist_triangle (u:=a) (v:=e) (w:=b)
    rw [SimpleGraph.dist_comm (u:=e) (v:=b)] at q
    exact q
  have r : z≤x+y := by
    have r := conn.dist_triangle (u:=b) (v:=a) (w:=e)
    rw [SimpleGraph.dist_comm (u:=b) (v:=a)] at r
    exact r
  let A := (x+y-z)/2
  let B := (x+z-y)/2
  let C := (y+z-x)/2
  obtain ⟨t, parity⟩ := score_even G c col conn a b e
  change x+y+z=t+t at parity
  have eq1 : x=A+B := by dsimp [A,B]; omega
  have eq2 : y=A+C := by dsimp [A,C]; omega
  have eq3 : z=B+C := by dsimp [B,C]; omega
  obtain ⟨i,j,k,ij,ik,jk,sum⟩ := tight_radii A B C (by omega) (by omega) (by omega)
  have ii : i<G.dist a b := by change i<x; omega
  have jj : j<G.dist b e := by change j<z; omega
  have kk : k<G.dist e a := by
    rw [SimpleGraph.dist_comm (u:=e) (v:=a)]
    change k<y
    omega
  have ba := ball_lower G reg c col conn a b i ii
  have bb := ball_lower G reg c col conn b e j jj
  have be' := ball_lower G reg c col conn e a k kk
  let U := ball G a i
  let W := ball G b j
  let Z := ball G e k
  have ab' : Disjoint U W := balls_separated G conn a b i j (by change i+j<x; omega)
  have ae' : Disjoint U Z := balls_separated G conn a e i k (by change i+k<y; omega)
  have bz' : Disjoint W Z := balls_separated G conn b e j k (by change j+k<z; omega)
  have h := card_le_univ ((U∪W)∪Z)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ae',bz'⟩),card_union_of_disjoint ab'] at h
  obtain ⟨half,hhalf⟩ := even_order G hd reg c col
  change 2*i+1≤U.card at ba
  change 2*j+1≤W.card at bb
  change 2*k+1≤Z.card at be'
  change x+y+z≤Fintype.card V
  omega

theorem triameter_le_order {d : ℕ} (hd : 0<d) (reg : ∀ x,G.degree x=d)
    (bip : G.IsBipartite) (conn : G.Connected) :
    TriangleFreeTriameter.triameter G≤Fintype.card V := by
  obtain ⟨color⟩ := bip
  have proper {x y : V} (xy : G.Adj x y) : color x≠color y := color.map_rel xy
  unfold TriangleFreeTriameter.triameter
  apply Finset.sup_le
  intro x _
  apply Finset.sup_le
  intro y hy
  apply Finset.sup_le
  intro z hz
  have h := any_triple_bound G hd reg color proper conn x y z
    (mem_erase.mp hy).1.symm (mem_erase.mp (mem_erase.mp hz).2).1.symm (mem_erase.mp hz).1.symm
  omega

theorem normalized1756 {d : ℕ} (hd : 0<d) (reg : ∀ x,G.degree x=d)
    (bip : G.IsBipartite) (conn : G.Connected) (C : Finset (Finset V))
    (cliq : ∀ S∈C,G.IsClique S) (cover : C.biUnion id=univ) :
    TriangleFreeTriameter.triameter G≤2*C.card := by
  obtain ⟨color⟩ := bip
  have small (S : Finset V) (hs : S∈C) : S.card≤2 := by
    by_contra! b
    obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp b
    have xy := opposite (show color a≠color b from color.map_rel (cliq S hs ha hb ab))
    have xz := opposite (show color a≠color c from color.map_rel (cliq S hs ha hc ac))
    have yz := opposite (show color b≠color c from color.map_rel (cliq S hs hb hc bc))
    omega
  have sz : Fintype.card V≤2*C.card := by
    calc
      Fintype.card V=(C.biUnion id).card := by rw [cover,card_univ]
      _ ≤ ∑ S∈C,S.card := card_biUnion_le
      _ ≤ ∑ _S∈C,(2:ℕ) := sum_le_sum small
      _ = 2*C.card := by simp [Nat.mul_comm]
  exact (triameter_le_order G hd reg ⟨color⟩ conn).trans sz

#print axioms triameter_le_order
#print axioms normalized1756
end BipartiteRegularTriameter
