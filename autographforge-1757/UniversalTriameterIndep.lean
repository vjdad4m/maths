import IndependentRadialPacking

namespace IndependentRadialPacking
open Finset SimpleGraph
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

private theorem odd_radii (A B C : ℕ) (ab : 0<A+B) (ac : 0<A+C) (bc : 0<B+C) :
    ∃ i j k : ℕ,
      i+j+2≤A+B+1 ∧ i+k+2≤A+C+1 ∧ j+k+2≤B+C+1 ∧
        A+B+C+2≤2*(i/2+j/2+k/2+3) := by
  by_cases a : A=0
  · exact ⟨A,B-1,C-1,by omega,by omega,by omega,by omega⟩
  by_cases b : B=0
  · exact ⟨A-1,B,C-1,by omega,by omega,by omega,by omega⟩
  by_cases c : C=0
  · exact ⟨A-1,B-1,C,by omega,by omega,by omega,by omega⟩
  by_cases A0 : A%2=0
  · exact ⟨A,B-1,C-1,by omega,by omega,by omega,by omega⟩
  by_cases B0 : B%2=0
  · exact ⟨A-1,B,C-1,by omega,by omega,by omega,by omega⟩
  by_cases C0 : C%2=0
  · exact ⟨A-1,B-1,C,by omega,by omega,by omega,by omega⟩
  exact ⟨A,B-1,C-1,by omega,by omega,by omega,by omega⟩

private theorem distances (conn : G.Connected) (a b c : V) :
    G.dist a b≤G.dist a c+G.dist b c ∧
    G.dist a c≤G.dist a b+G.dist b c ∧ G.dist b c≤G.dist a b+G.dist a c := by
  have p := conn.dist_triangle (u:=a) (v:=c) (w:=b)
  have q := conn.dist_triangle (u:=a) (v:=b) (w:=c)
  have r := conn.dist_triangle (u:=b) (v:=a) (w:=c)
  rw [SimpleGraph.dist_comm (u:=c) (v:=b)] at p
  rw [SimpleGraph.dist_comm (u:=b) (v:=a)] at r
  exact ⟨p,q,r⟩

theorem any_triple_indep_bound (conn : G.Connected) (a b c : V) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    G.dist a b+G.dist a c+G.dist b c+1≤4*G.indepNum ∧
    ((G.dist a b+G.dist a c+G.dist b c)%2=0 →
      G.dist a b+G.dist a c+G.dist b c+2≤4*G.indepNum) := by
  let x := G.dist a b
  let y := G.dist a c
  let z := G.dist b c
  have xl : 0<x := conn.pos_dist_of_ne ab
  have yl : 0<y := conn.pos_dist_of_ne ac
  have zl : 0<z := conn.pos_dist_of_ne bc
  obtain ⟨tri1,tri2,tri3⟩ := distances G conn a b c
  change x≤y+z at tri1
  change y≤x+z at tri2
  change z≤x+y at tri3
  let A := (x+y-z)/2
  let B := (x+z-y)/2
  let C := (y+z-x)/2
  have ax : 2*x+2≤4*G.indepNum := two_dist_le_four_indep_sub_two G conn a b
  have ay : 2*y+2≤4*G.indepNum := two_dist_le_four_indep_sub_two G conn a c
  have az : 2*z+2≤4*G.indepNum := two_dist_le_four_indep_sub_two G conn b c
  change x+y+z+1≤4*G.indepNum ∧ ((x+y+z)%2=0 → x+y+z+2≤4*G.indepNum)
  by_cases even : (x+y+z)%2=0
  · have ex : x=A+B := by dsimp [A,B]; omega
    have ey : y=A+C := by dsimp [A,C]; omega
    have ez : z=B+C := by dsimp [B,C]; omega
    suffices h : x+y+z+2≤4*G.indepNum by omega
    by_cases a0 : A=0
    · omega
    by_cases b0 : B=0
    · omega
    by_cases c0 : C=0
    · omega
    let i := A-1
    let j := B-1
    let k := C-1
    have pab : i+j+2≤G.dist a b := by change i+j+2≤x; dsimp [i,j]; omega
    have pac : i+k+2≤G.dist a c := by change i+k+2≤y; dsimp [i,k]; omega
    have pbc : j+k+2≤G.dist b c := by change j+k+2≤z; dsimp [j,k]; omega
    obtain ⟨I,ind,cn,within⟩ := indep_packing G conn a b c i j k pab pac pbc
    by_cases all : A%2=0 ∧ B%2=0 ∧ C%2=0
    · have ii : 0 < i := by dsimp [i]; omega
      have jj : 0 < j := by dsimp [j]; omega
      have kk : 0 < k := by dsimp [k]; omega
      have within' (v : V) (hv : v∈I) :
          G.dist a v≤ i-1 ∨ G.dist b v≤ j-1 ∨ G.dist c v≤ k-1 := by
        have p := within v hv
        dsimp [i,j,k] at p ⊢
        omega
      have bump := with_gap_vertex G conn a b c i j k ii jj kk pab pac I ind within'
      dsimp [i,j,k] at cn
      omega
    · have bound := ind.card_le_indepNum
      dsimp [i,j,k] at cn
      omega
  · have ex : x=A+B+1 := by dsimp [A,B]; omega
    have ey : y=A+C+1 := by dsimp [A,C]; omega
    have ez : z=B+C+1 := by dsimp [B,C]; omega
    suffices h : x+y+z+1≤4*G.indepNum by simp [h,even]
    by_cases dab : 0<A+B
    · by_cases dac : 0<A+C
      · by_cases dbc : 0<B+C
        · obtain ⟨i,j,k,pij,pik,pjk,sz⟩ := odd_radii A B C dab dac dbc
          obtain ⟨I,ind,cn,_⟩ := indep_packing G conn a b c i j k
            (by change i+j+2≤x; omega) (by change i+k+2≤y; omega) (by change j+k+2≤z; omega)
          have bound := ind.card_le_indepNum
          omega
        · omega
      · omega
    · omega

theorem universal_triameter_bound (conn : G.Connected) :
    TriangleFreeTriameter.triameter G≤4*G.indepNum-1 := by
  unfold TriangleFreeTriameter.triameter
  apply Finset.sup_le
  intro a _
  apply Finset.sup_le
  intro b hb
  apply Finset.sup_le
  intro c hc
  have h := (any_triple_indep_bound G conn a b c (mem_erase.mp hb).1.symm
    (mem_erase.mp (mem_erase.mp hc).2).1.symm (mem_erase.mp hc).1.symm).1
  omega

#print axioms any_triple_indep_bound
#print axioms universal_triameter_bound
end IndependentRadialPacking
