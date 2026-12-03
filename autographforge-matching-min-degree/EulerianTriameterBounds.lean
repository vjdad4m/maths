import EulerianDiameter

namespace EulerianDiameter
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem balls_disjoint (co : G.Connected) {x y : V} {r s : ℕ} (h : r+s<G.dist x y) :
    Disjoint (ball G x r) (ball G y s) := by
  apply Finset.disjoint_left.mpr
  intro v xv yv
  have a : G.dist x v≤r := (mem_filter.mp xv).2
  have b : G.dist y v≤s := (mem_filter.mp yv).2
  have c : G.dist x y≤G.dist x v+G.dist v y := co.dist_triangle
  rw [dist_comm (u:=v) (v:=y)] at c
  omega

omit [DecidableRel G.Adj] in
private theorem pack_three (co : G.Connected) {x y z : V} {r s t : ℕ}
    (xy : r+s<G.dist x y) (xz : r+t<G.dist x z) (yz : s+t<G.dist y z) :
    (ball G x r).card+(ball G y s).card+(ball G z t).card≤Fintype.card V := by
  classical
  let A := ball G x r
  let B := ball G y s
  let C := ball G z t
  have ab : Disjoint A B := balls_disjoint G co (x:=x) (y:=y) xy
  have ac : Disjoint A C := balls_disjoint G co (x:=x) (y:=z) xz
  have bc : Disjoint B C := balls_disjoint G co (x:=y) (y:=z) yz
  have h := card_le_univ (A∪B∪C)
  rwa [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨ac,bc⟩),
    card_union_of_disjoint ab] at h

omit [DecidableRel G.Adj] in
private theorem three_ball_arithmetic (co : G.Connected) (cuts : NoSingletonCut G)
    {x y z : V} {r s t : ℕ}
    (xy : r+s<G.dist x y) (xz : r+t<G.dist x z) (yz : s+t<G.dist y z) :
    let n := Fintype.card V
    4*n ≥ 6*(r+s+t)+12+2*(r%2+s%2+t%2) := by
  have X := ball_order_of_cut G co cuts x y r (by omega)
  have Y := ball_order_of_cut G co cuts y z s (by omega)
  have Z := ball_order_of_cut G co cuts z x t (by rw [dist_comm]; omega)
  have K := pack_three G co (x:=x) (y:=y) (z:=z) xy xz yz
  omega

private theorem radii_even (a b c : ℕ) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    ∃ i j k : ℕ,i+j<a+b ∧ i+k<a+c ∧ j+k<b+c ∧
      6*(a+b+c)+2≤6*(i+j+k)+12+2*(i%2+j%2+k%2) := by
  by_cases hb : b%2=0
  · exact ⟨a,b-1,c-1,by omega,by omega,by omega,by omega⟩
  by_cases hc : c%2=0
  · exact ⟨a,b-1,c-1,by omega,by omega,by omega,by omega⟩
  by_cases ha : a%2=0
  · exact ⟨a-1,b,c-1,by omega,by omega,by omega,by omega⟩
  exact ⟨a,b-1,c-1,by omega,by omega,by omega,by omega⟩

omit [DecidableRel G.Adj] in
/-- Pairwise distances of any three vertices in a connected graph without a
single-edge cut.  In particular this applies to their maximum, the triameter. -/
theorem triameter_pointwise_of_cut (co : G.Connected) (cuts : NoSingletonCut G) (x y z : V) :
    3*(G.dist x y+G.dist x z+G.dist y z)+2≤4*Fintype.card V := by
  let p := G.dist x y
  let q := G.dist x z
  let r := G.dist y z
  change 3*(p+q+r)+2≤4*Fintype.card V
  have P : G.dist x y≤G.dist x z+G.dist z y := co.dist_triangle
  rw [dist_comm (u:=z) (v:=y)] at P
  change p≤q+r at P
  have Q : q≤p+r := co.dist_triangle
  have R : G.dist y z≤G.dist y x+G.dist x z := co.dist_triangle
  rw [dist_comm (u:=y) (v:=x)] at R
  change r≤p+q at R
  by_cases h0 : p+q=r
  · have eq := pair_distance_bound_of_cut G co cuts y z
    change 3*r+2≤2*Fintype.card V at eq
    omega
  by_cases h1 : p+r=q
  · have eq := pair_distance_bound_of_cut G co cuts x z
    change 3*q+2≤2*Fintype.card V at eq
    omega
  by_cases h2 : q+r=p
  · have eq := pair_distance_bound_of_cut G co cuts x y
    change 3*p+2≤2*Fintype.card V at eq
    omega
  let a := (p+q-r)/2
  let b := (p+r-q)/2
  let c := (q+r-p)/2
  have aux {i j k : ℕ} (p' : i+j<p) (q' : i+k<q) (r' : j+k<r) :
      4*Fintype.card V ≥ 6*(i+j+k)+12+2*(i%2+j%2+k%2) :=
    three_ball_arithmetic G co cuts (x:=x) (y:=y) (z:=z) p' q' r'
  by_cases H : (p+q+r)%2=0
  · have pq : p=a+b := by dsimp [a,b]; omega
    have pr : q=a+c := by dsimp [a,c]; omega
    have qr : r=b+c := by dsimp [b,c]; omega
    have ap : 0<a := by omega
    have bp : 0<b := by omega
    have cp : 0<c := by omega
    obtain ⟨i,j,k,ij,ik,jk,lb⟩ := radii_even a b c ap bp cp
    have h := aux (by rw [pq]; exact ij) (by rw [pr]; exact ik) (by rw [qr]; exact jk)
    clear_value a b c
    omega
  · have pq : p=a+b+1 := by dsimp [a,b]; omega
    have pr : q=a+c+1 := by dsimp [a,c]; omega
    have qr : r=b+c+1 := by dsimp [b,c]; omega
    have x := aux (i:=a) (j:=b) (k:=c) (by rw [pq]; omega) (by rw [pr]; omega) (by rw [qr]; omega)
    clear_value a b c
    omega

/-- The maximum over three distinct vertices, or zero when none exist. -/
noncomputable def triameter : ℕ := univ.sup fun x=>
  (univ.erase x).sup fun y=>((univ.erase x).erase y).sup fun z=>
    G.dist x y+G.dist x z+G.dist y z

omit [DecidableRel G.Adj] in
theorem triameter_bound_of_cut (co : G.Connected) (cuts : NoSingletonCut G) :
    3*triameter G+2≤4*Fintype.card V := by
  have B : triameter G≤(4*Fintype.card V-2)/3 := by
    unfold triameter
    apply Finset.sup_le
    intro x _
    apply Finset.sup_le
    intro y _
    apply Finset.sup_le
    intro z _
    have h := triameter_pointwise_of_cut G co cuts x y z
    omega
  let _ : Nonempty V := co.nonempty
  have n : 0<Fintype.card V := Fintype.card_pos
  omega

theorem row5254 (co : G.Connected) (ev : ∀ v,Even (G.degree v)) :
    3*triameter G+2≤4*Fintype.card V :=
  triameter_bound_of_cut G co (even_no_singleton_cut G ev)

#print axioms triameter_pointwise_of_cut
#print axioms triameter_bound_of_cut
#print axioms row5254
end EulerianDiameter
