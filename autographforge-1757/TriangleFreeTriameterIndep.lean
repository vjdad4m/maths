import UniversalTriameterIndep

namespace IndependentRadialPacking
open Finset SimpleGraph
open private layer_exists adjacent_step union_indep separated from IndependentRadialPacking
open private distances from UniversalTriameterIndep
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option linter.unusedSectionVars false

private theorem nontrivial_quad_counts (A B C : ℕ) (sum : (A+B+C)%2=0)
    (non : ¬(A%2=0 ∧ B%2=0 ∧ C%2=0)) :
    ∃ i j k : ℕ,
      i+j+2≤A+B+1 ∧ i+k+2≤A+C+1 ∧ j+k+2≤B+C+1 ∧
        A+B+C+4≤2*(i/2+j/2+k/2+3) := by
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
  exact ⟨A-1,B-1,C,by omega,by omega,by omega,by omega⟩

private theorem even_arm (conn : G.Connected) (a b : V) (L : ℕ)
    (even : L%2=0) (le : L≤G.dist a b) :
    ∃ I : Finset V,G.IsIndepSet I ∧ I.card=L/2 ∧ ∀ u∈I,G.dist a u+2≤L := by
  by_cases z : L=0
  · subst L
    exact ⟨∅,by simp,by simp,by simp⟩
  obtain ⟨I,ind,c,inside⟩ := radial_independent G conn a b (L-2) (by omega)
  refine ⟨I,ind,by omega,?_⟩
  intro u hu
  have h := inside u hu
  omega

private theorem markers (conn : G.Connected)
    (tri : ∀ u v w,G.Adj u v → G.Adj u w → ¬G.Adj v w)
    (a b c : V) (A B C : ℕ) (ab : G.dist a b=A+B+1) (ac : G.dist a c=A+C+1)
    (bc : G.dist b c=B+C+1) (ae : A%2=0) (be : B%2=0) (ce : C%2=0) :
    (A+B+C)/2+2≤G.indepNum := by
  have ca : G.dist c a=A+C+1 := SimpleGraph.dist_comm.trans ac
  have ba : G.dist b a=A+B+1 := SimpleGraph.dist_comm.trans ab
  have cb : G.dist c b=B+C+1 := SimpleGraph.dist_comm.trans bc
  obtain ⟨a',am⟩ := layer_exists G conn a b A (by omega)
  obtain ⟨b',bm⟩ := layer_exists G conn b c B (by omega)
  obtain ⟨c',cm⟩ := layer_exists G conn c a C (by omega)
  have bound (u v w : V) (s t : ℕ) (d : G.dist u v=s+t+1) (e : G.dist u w=s) :
      t+1≤G.dist v w := by
    have h := conn.dist_triangle (u:=u) (v:=w) (w:=v)
    rw [SimpleGraph.dist_comm (u:=w) (v:=v)] at h
    omega
  have abm := bound a b a' A B ab am
  have acm := bound a c a' A C ac am
  have bam := bound b a b' B A (by omega) bm
  have bcm := bound b c b' B C bc bm
  have cam := bound c a c' C A (by omega) cm
  have cbm := bound c b c' C B (by omega) cm
  have neAB : a'≠b' := by intro e; rw [e,bm] at abm; omega
  have neAC : a'≠c' := by intro e; rw [e,cm] at acm; omega
  have neBC : b'≠c' := by intro e; rw [e,cm] at bcm; omega
  obtain ⟨X,xi,xs,xm⟩ := even_arm G conn a b A ae (by omega)
  obtain ⟨Y,yi,ys,ym⟩ := even_arm G conn b c B be (by omega)
  obtain ⟨Z,zi,zs,zm⟩ := even_arm G conn c a C ce (by omega)
  have XY (u) (ux : u∈X) (v) (vy : v∈Y) : u≠v ∧ ¬G.Adj u v := by
    have hu := xm u ux
    have hv := ym v vy
    exact separated G conn a b (A-2) (B-2) (by omega) (x:=u) (y:=v) (by omega) (by omega)
  have XZ (u) (ux : u∈X) (v) (vz : v∈Z) : u≠v ∧ ¬G.Adj u v := by
    have hu := xm u ux
    have hv := zm v vz
    exact separated G conn a c (A-2) (C-2) (by omega) (x:=u) (y:=v) (by omega) (by omega)
  have YZ (u) (uy : u∈Y) (v) (vz : v∈Z) : u≠v ∧ ¬G.Adj u v := by
    have hu := ym u uy
    have hv := zm v vz
    exact separated G conn b c (B-2) (C-2) (by omega) (x:=u) (y:=v) (by omega) (by omega)
  let D := X∪Y∪Z
  have di : G.IsIndepSet D := by
    apply union_indep G (union_indep G xi yi (fun x hx y hy=>(XY x hx y hy).2)) zi
    intro x hx y hy
    rcases mem_union.mp hx with h|h
    · exact (XZ x h y hy).2
    · exact (YZ x h y hy).2
  have disXY : Disjoint X Y := Finset.disjoint_left.mpr (fun x hx hy=>(XY x hx x hy).1 rfl)
  have disXZ : Disjoint X Z := Finset.disjoint_left.mpr (fun x hx hz=>(XZ x hx x hz).1 rfl)
  have disYZ : Disjoint Y Z := Finset.disjoint_left.mpr (fun x hy hz=>(YZ x hy x hz).1 rfl)
  have dsize : D.card=(A+B+C)/2 := by
    dsimp [D]
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disXZ,disYZ⟩),card_union_of_disjoint disXY,xs,ys,zs]
    omega
  have chooseTwo : ∃ u v,u≠v ∧ ¬G.Adj u v ∧
      (u=a' ∨ u=b' ∨ u=c') ∧ (v=a' ∨ v=b' ∨ v=c') := by
    by_cases h : G.Adj a' b'
    · by_cases j : G.Adj a' c'
      · exact ⟨b',c',neBC,tri _ _ _ h j,Or.inr (Or.inl rfl),Or.inr (Or.inr rfl)⟩
      · exact ⟨a',c',neAC,j,Or.inl rfl,Or.inr (Or.inr rfl)⟩
    · exact ⟨a',b',neAB,h,Or.inl rfl,Or.inr (Or.inl rfl)⟩
  obtain ⟨u,v,ne,h,um,vm⟩ := chooseTwo
  have away (w : V) (hw : w=a' ∨ w=b' ∨ w=c') : A≤G.dist a w ∧ B≤G.dist b w ∧ C≤G.dist c w := by
    rcases hw with rfl|rfl|rfl <;> omega
  have skip (w : V) (hw : w=a' ∨ w=b' ∨ w=c') (x : V) (hx : x∈D) : x≠w ∧ ¬G.Adj x w := by
    obtain ⟨aw,bw,cw⟩ := away w hw
    rcases mem_union.mp hx with hx|hx
    · rcases mem_union.mp hx with hx|hx
      · have p := xm x hx
        exact ⟨fun e=>by rw [e] at p; omega,fun e=>by have q := adjacent_step G conn a e; omega⟩
      · have p := ym x hx
        exact ⟨fun e=>by rw [e] at p; omega,fun e=>by have q := adjacent_step G conn b e; omega⟩
    · have p := zm x hx
      exact ⟨fun e=>by rw [e] at p; omega,fun e=>by have q := adjacent_step G conn c e; omega⟩
  let E : Finset V := {u,v}
  have ei : G.IsIndepSet E := by
    intro a ha b hb n e
    change a∈({u,v}:Finset V) at ha
    change b∈({u,v}:Finset V) at hb
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact n rfl
    · exact h e
    · exact h e.symm
    · exact n rfl
  have se (x) (dx : x∈D) (y) (ey : y∈E) : x≠y ∧ ¬G.Adj x y := by
    change y∈({u,v}:Finset V) at ey
    simp only [mem_insert,mem_singleton] at ey
    rcases ey with eu|ev
    · subst y
      exact skip u um x dx
    · subst y
      exact skip v vm x dx
  have dis : Disjoint D E := Finset.disjoint_left.mpr (fun x hx hy=>(se x hx x hy).1 rfl)
  have k := (union_indep G di ei (fun x hx y hy=>(se x hx y hy).2)).card_le_indepNum
  rw [card_union_of_disjoint dis,dsize] at k
  have eSize : E.card=2 := card_pair ne
  rwa [eSize] at k

theorem triangle_free_triple_bound (conn : G.Connected)
    (tri : ∀ u v w,G.Adj u v → G.Adj u w → ¬G.Adj v w)
    (a b c : V) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    G.dist a b+G.dist a c+G.dist b c+2≤4*G.indepNum := by
  let x := G.dist a b
  let y := G.dist a c
  let z := G.dist b c
  have univ := any_triple_indep_bound G conn a b c ab ac bc
  change x+y+z+1≤4*G.indepNum ∧ ((x+y+z)%2=0 → x+y+z+2≤4*G.indepNum) at univ
  change x+y+z+2≤4*G.indepNum
  by_cases par : (x+y+z)%2=0
  · exact univ.2 par
  obtain ⟨tri1,tri2,tri3⟩ := distances G conn a b c
  change x≤y+z at tri1
  change y≤x+z at tri2
  change z≤x+y at tri3
  let A := (x+y-z)/2
  let B := (x+z-y)/2
  let C := (y+z-x)/2
  have ex : x=A+B+1 := by dsimp [A,B]; omega
  have ey : y=A+C+1 := by dsimp [A,C]; omega
  have ez : z=B+C+1 := by dsimp [B,C]; omega
  by_cases sum : (A+B+C)%2=0
  · by_cases all : A%2=0 ∧ B%2=0 ∧ C%2=0
    · have h := markers G conn tri a b c A B C ex ey ez all.1 all.2.1 all.2.2
      omega
    · obtain ⟨i,j,k,ij,ik,jk,sz⟩ := nontrivial_quad_counts A B C sum all
      obtain ⟨I,hi,hc,_⟩ := indep_packing G conn a b c i j k
        (by change i+j+2≤x; omega) (by change i+k+2≤y; omega) (by change j+k+2≤z; omega)
      have sz' := hi.card_le_indepNum
      omega
  · omega

theorem triangle_free_triameter_bound (conn : G.Connected)
    (tri : ∀ u v w,G.Adj u v → G.Adj u w → ¬G.Adj v w) :
    TriangleFreeTriameter.triameter G≤4*G.indepNum-2 := by
  unfold TriangleFreeTriameter.triameter
  apply Finset.sup_le
  intro a _
  apply Finset.sup_le
  intro b hb
  apply Finset.sup_le
  intro c hc
  have h := triangle_free_triple_bound G conn tri a b c (mem_erase.mp hb).1.symm
    (mem_erase.mp (mem_erase.mp hc).2).1.symm (mem_erase.mp hc).1.symm
  omega

#print axioms triangle_free_triameter_bound
end IndependentRadialPacking
