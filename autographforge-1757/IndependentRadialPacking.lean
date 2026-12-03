import TriangleFreeTriameter
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace IndependentRadialPacking
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option linter.unusedSectionVars false

private theorem crossing (h : G.Connected) (P : V→Prop) {a b : V} (ha : P a) (hb : ¬P b) :
    ∃ u v,P u ∧ ¬P v ∧ G.Adj u v := by
  by_contra no
  apply hb
  clear hb
  have r := (G.reachable_iff_reflTransGen a b).mp (h a b)
  induction r with
  | refl => exact ha
  | tail _ e ih =>
    by_contra neg
    exact no ⟨_,_,ih,neg,e⟩

private theorem adjacent_step (conn : G.Connected) (a : V) {x y : V} (e : G.Adj x y) :
    G.dist a y≤G.dist a x+1 := by
  have h := conn.dist_triangle (u:=a) (v:=x) (w:=y)
  rwa [dist_eq_one_iff_adj.mpr e] at h

private theorem layer_exists (conn : G.Connected) (a b : V) (n : ℕ)
    (h : n≤G.dist a b) : ∃ x,G.dist a x=n := by
  by_cases z : n=0
  · exact ⟨a,by simp [z]⟩
  obtain ⟨x,y,hx,hy,xy⟩ := crossing G conn (fun v=>G.dist a v<n)
    (by simp; omega : G.dist a a<n) (by omega : ¬G.dist a b<n)
  have q := adjacent_step G conn a xy
  exact ⟨y,by omega⟩

theorem radial_independent (conn : G.Connected) (a b : V) (r : ℕ)
    (h : r≤G.dist a b) :
    ∃ I : Finset V, G.IsIndepSet I ∧ I.card=r/2+1 ∧ ∀ x∈I,G.dist a x≤2*(r/2) := by
  classical
  have all (i : Fin (r/2+1)) : ∃ x,G.dist a x=2*i.val := layer_exists G conn a b _ (by
    have iL := i.isLt
    omega)
  choose f fdist using all
  have inj : Function.Injective f := by
    intro i j e
    have h := congrArg (G.dist a) e
    rw [fdist,fdist] at h
    exact Fin.ext (by omega)
  let I : Finset V := univ.map ⟨f,inj⟩
  refine ⟨I,?_,by simp [I],?_⟩
  · intro x hx y hy ne adj
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hy
    have n : i.val≠j.val := fun eq=>ne (congrArg f (Fin.ext eq))
    have w := adjacent_step G conn a adj
    have z := adjacent_step G conn a adj.symm
    change G.dist a (f j)≤G.dist a (f i)+1 at w
    change G.dist a (f i)≤G.dist a (f j)+1 at z
    rw [fdist,fdist] at w z
    omega
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    change G.dist a (f i)≤2*(r/2)
    rw [fdist]
    have lt := i.isLt
    omega

private theorem separated (conn : G.Connected) (a b : V) (i j : ℕ)
    (sep : i+j+2≤G.dist a b) {x y : V} (hx : G.dist a x ≤ i) (hy : G.dist b y ≤ j) :
    x≠y ∧ ¬G.Adj x y := by
  refine ⟨?_,?_⟩
  · intro eq
    subst y
    have h := conn.dist_triangle (u:=a) (v:=x) (w:=b)
    rw [SimpleGraph.dist_comm (u:=x) (v:=b)] at h
    omega
  · intro e
    have h := conn.dist_triangle (u:=a) (v:=x) (w:=b)
    have t := conn.dist_triangle (u:=x) (v:=y) (w:=b)
    rw [dist_eq_one_iff_adj.mpr e,SimpleGraph.dist_comm (u:=y) (v:=b)] at t
    omega

private theorem union_indep {A B : Finset V} (a : G.IsIndepSet A) (b : G.IsIndepSet B)
    (sep : ∀ x∈A,∀ y∈B,¬G.Adj x y) : G.IsIndepSet (A∪B : Finset V) := by
  intro x hx y hy ne adj
  change x∈A∪B at hx
  change y∈A∪B at hy
  rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with j|j
  · exact a h j ne adj
  · exact sep x h y j adj
  · exact sep y j x h adj.symm
  · exact b h j ne adj

theorem indep_packing (conn : G.Connected) (a b c : V) (i j k : ℕ)
    (ab : i+j+2≤G.dist a b) (ac : i+k+2≤G.dist a c) (bc : j+k+2≤G.dist b c) :
    ∃ I : Finset V,G.IsIndepSet I ∧ I.card=i/2+j/2+k/2+3 ∧
      ∀ x∈I, G.dist a x≤2*(i/2) ∨ G.dist b x≤2*(j/2) ∨ G.dist c x≤2*(k/2) := by
  obtain ⟨A,ai,asize,am⟩ := radial_independent G conn a b i (by omega)
  obtain ⟨B,bi,bsize,bm⟩ := radial_independent G conn b c j (by omega)
  have ck : k≤G.dist c a := by rw [SimpleGraph.dist_comm (u:=c) (v:=a)]; omega
  obtain ⟨C,ci,csize,cm⟩ := radial_independent G conn c a k ck
  have pAB (x) (hx : x∈A) (y) (hy : y∈B) : x≠y ∧ ¬G.Adj x y :=
    separated G conn a b i j ab (x:=x) (y:=y) (by have h := am x hx; omega) (by have h := bm y hy; omega)
  have pAC (x) (hx : x∈A) (y) (hy : y∈C) : x≠y ∧ ¬G.Adj x y :=
    separated G conn a c i k ac (x:=x) (y:=y) (by have h := am x hx; omega) (by have h := cm y hy; omega)
  have pBC (x) (hx : x∈B) (y) (hy : y∈C) : x≠y ∧ ¬G.Adj x y :=
    separated G conn b c j k bc (x:=x) (y:=y) (by have h := bm x hx; omega) (by have h := cm y hy; omega)
  have dAB : Disjoint A B := Finset.disjoint_left.mpr (fun x ax bx=>(pAB x ax x bx).1 rfl)
  have dAC : Disjoint A C := Finset.disjoint_left.mpr (fun x ax cx=>(pAC x ax x cx).1 rfl)
  have dBC : Disjoint B C := Finset.disjoint_left.mpr (fun x bx cx=>(pBC x bx x cx).1 rfl)
  have abc : G.IsIndepSet (A∪B∪C : Finset V) := by
    apply union_indep G (union_indep G ai bi (fun x ax y by'=>(pAB x ax y by').2)) ci
    intro x hx y hy
    rcases mem_union.mp hx with h|h
    · exact (pAC x h y hy).2
    · exact (pBC x h y hy).2
  refine ⟨A∪B∪C,abc,?_,?_⟩
  · rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dAC,dBC⟩),card_union_of_disjoint dAB,asize,bsize,csize]
    omega
  · intro x hx
    rcases mem_union.mp hx with h|h
    · rcases mem_union.mp h with v|v
      · exact Or.inl (am x v)
      · exact Or.inr (Or.inl (bm x v))
    · exact Or.inr (Or.inr (cm x h))

theorem with_gap_vertex (conn : G.Connected) (a b c : V) (i j k : ℕ)
    (ip : 0 < i) (jp : 0 < j) (kp : 0 < k)
    (ab : i+j+2≤G.dist a b) (ac : i+k+2≤G.dist a c)
    (I : Finset V) (ind : G.IsIndepSet I)
    (inside : ∀ x∈I,G.dist a x≤ i-1 ∨ G.dist b x≤ j-1 ∨ G.dist c x≤ k-1) :
    I.card+1≤G.indepNum := by
  obtain ⟨u,v,uh,vh,uv⟩ := crossing G conn (fun w=>G.dist a w≤ i)
    (by simp : G.dist a a≤ i) (by omega : ¬G.dist a b≤ i)
  have vB : ¬G.dist b v≤ j := fun bad=>(separated G conn a b i j ab uh bad).2 uv
  have vC : ¬G.dist c v≤ k := fun bad=>(separated G conn a c i k ac uh bad).2 uv
  have outside : v∉I := by
    intro h
    rcases inside v h with z|z|z
    · exact vh (by omega)
    · exact vB (by omega)
    · exact vC (by omega)
  have edge (x : V) (hx : x∈I) : ¬G.Adj x v := by
    intro e
    rcases inside x hx with h|h|h
    · have q := adjacent_step G conn a e
      exact vh (by omega)
    · have q := adjacent_step G conn b e
      exact vB (by omega)
    · have q := adjacent_step G conn c e
      exact vC (by omega)
  have fresh : G.IsIndepSet (insert v I : Finset V) := by
    intro x hx y hy ne e
    change x∈insert v I at hx
    change y∈insert v I at hy
    rcases mem_insert.mp hx with rfl|h <;> rcases mem_insert.mp hy with rfl|j
    · exact ne rfl
    · exact edge y j e.symm
    · exact edge x h e
    · exact ind h j ne e
  have l := fresh.card_le_indepNum
  rwa [card_insert_of_notMem outside] at l

theorem two_dist_le_four_indep_sub_two (conn : G.Connected) (a b : V) :
    2*G.dist a b+2≤4*G.indepNum := by
  obtain ⟨I,h,c,_⟩ := radial_independent G conn a b (G.dist a b) le_rfl
  have p := h.card_le_indepNum
  omega

#print axioms indep_packing
end IndependentRadialPacking
