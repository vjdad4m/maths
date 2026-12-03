import CographStructure1816
import SmallResidue
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CographResidue1816
open Finset SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

def Cograph (G : SimpleGraph V) := ¬ CographStructure1816.InducedPath G 4
noncomputable def degreeList := (univ : Finset V).toList.map (fun x=>G.degree x)
noncomputable def residue := SmallResidue.residueSequence (degreeList G)
noncomputable def diameter := univ.sup fun x => univ.sup fun y => G.dist x y

theorem join_at (n2 : 2≤Fintype.card V) (con : G.Connected) (cog : Cograph G) (x : V) :
    ∃ (A : V→Prop) (y : V),A x ∧ ¬A y ∧ ∀ u v,A u→¬A v→G.Adj u v := by
  classical
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have disc : ¬Gᶜ.Connected := fun hc=>cog (CographStructure1816.four_of_connected_complement G con hc)
  have other : ∃ y,¬Gᶜ.Reachable x y := by
    by_contra! every
    exact disc ⟨fun u v=>(every u).symm.trans (every v)⟩
  obtain ⟨y,hy⟩ := other
  refine ⟨Gᶜ.Reachable x,y,.rfl,hy,?_⟩
  intro u v hu hv
  by_contra miss
  have ne : u≠v := fun e=>hv (e ▸ hu)
  exact hv (hu.trans (((G.compl_adj _ _).mpr ⟨ne,miss⟩).reachable))

theorem dist_le_two (n2 : 2≤Fintype.card V) (con : G.Connected) (cog : Cograph G) (x z : V) :
    G.dist x z≤2 := by
  classical
  obtain ⟨A,y,hx,hy,cross⟩ := join_at G n2 con cog x
  by_cases hz : A z
  · have one := SimpleGraph.dist_eq_one_iff_adj.mpr (cross x y hx hy)
    have two := SimpleGraph.dist_eq_one_iff_adj.mpr (cross z y hz hy).symm
    have t := con.dist_triangle (u:=x) (v:=y) (w:=z)
    omega
  · rw [SimpleGraph.dist_eq_one_iff_adj.mpr (cross x z hx hz)]
    decide

theorem subcubic_order (n2 : 2≤Fintype.card V) (con : G.Connected) (cog : Cograph G)
    (deg : ∀ v,G.degree v≤3) : Fintype.card V≤6 := by
  classical
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨A,y,hx,hy,cross⟩ := join_at G n2 con cog x
  let L := (univ : Finset V).filter A
  let R := (univ : Finset V) \ L
  have Lsub : L⊆G.neighborFinset y := by
    intro z hz
    exact (G.mem_neighborFinset y z).mpr (cross z y (mem_filter.mp hz).2 hy).symm
  have Rsub : R⊆G.neighborFinset x := by
    intro z hz
    exact (G.mem_neighborFinset x z).mpr (cross x z hx (by simpa [L] using (mem_sdiff.mp hz).2))
  have c1 := (card_le_card Lsub).trans (deg y)
  have c2 := (card_le_card Rsub).trans (deg x)
  have eq := card_sdiff_add_card_eq_card (subset_univ L)
  change R.card+L.card=univ.card at eq
  rw [card_univ] at eq
  omega

private theorem list_len : (degreeList G).length=Fintype.card V := by simp [degreeList]

private theorem degrees_even : (degreeList G).sum%2=0 := by
  have h : (degreeList G).sum=∑ v,G.degree v := by
    unfold degreeList
    rw [←Multiset.sum_coe,←Multiset.map_coe,Finset.coe_toList]
    rfl
  rw [h,G.sum_degrees_eq_twice_card_edges]
  omega

private theorem deg_mem (x : V) : G.degree x∈degreeList G := by
  exact List.mem_map.mpr ⟨x,by simp, rfl⟩

private theorem full (x : V) (h : G.degree x=Fintype.card V-1) : ∀ y,x≠y→G.Adj x y := by
  intro y ne
  exact ((G.degree_eq_card_sub_one x).mp h) ne

private theorem family_complete (d : ℕ) {xs : List ℕ} (p : (degreeList G).Perm xs)
    (values : ∀ x∈xs,x=d) (n : Fintype.card V=d+1) :
    ∀ x y,x≠y→G.Adj x y := by
  intro x y ne
  have v := values (G.degree x) (p.mem_iff.mp (deg_mem G x))
  exact full G x (by omega) y ne

private theorem degree_one_count :
    ((univ : Finset V).filter (fun x=>G.degree x=1)).card=(degreeList G).count 1 := by
  let C := (univ : Finset V).filter (fun x=>G.degree x=1)
  let D := (univ : Finset V).toList.filter (fun x=>G.degree x=1)
  have nd : D.Nodup := List.Nodup.filter _ (nodup_toList _)
  have p : C.toList.Perm D := (List.perm_ext_iff_of_nodup (nodup_toList _) nd).mpr (by
    intro x
    simp [C,D])
  have len : C.card=D.length := by simpa only [length_toList] using p.length_eq
  change C.card=_
  rw [len]
  unfold degreeList D
  rw [List.count_eq_length_filter,List.filter_map,List.length_map]
  rfl

private theorem impossible_3331 (p : (degreeList G).Perm [3,3,3,1]) : False := by
  have n : Fintype.card V=4 := by simpa [list_len] using p.length_eq
  have pick : ∃ x : V,G.degree x=1 := by
    have m := p.mem_iff.mpr (show 1∈([3,3,3,1] : List ℕ) by decide)
    obtain ⟨x,_,e⟩ := List.mem_map.mp m
    exact ⟨x,e⟩
  obtain ⟨x,hx⟩ := pick
  have nbh : (G.neighborFinset x).card=1 := (card_neighborFinset_eq_degree _ _).trans hx
  obtain ⟨y,hy⟩ := card_pos.mp (show 0<(G.neighborFinset x).card by omega)
  have pr : ({x,y} : Finset V).card≤2 := (card_insert_le _ _).trans (by simp)
  have extra : ∃ z : V,z∉({x,y} : Finset V) := by
    by_contra! all
    have eq : ({x,y} : Finset V)=univ := eq_univ_of_forall all
    rw [eq,card_univ,n] at pr
    omega
  obtain ⟨z,hz⟩ := extra
  have zne : z≠x := fun e=>hz (e.symm ▸ mem_insert_self _ _)
  have zny : z≠y := fun e=>hz (mem_insert.mpr (Or.inr (mem_singleton.mpr e)))
  have absent : ¬G.Adj x z := by
    intro adj
    have zz : z∈G.neighborFinset x := (G.mem_neighborFinset x z).mpr adj
    have lim := card_le_card (show ({z,y} : Finset V)⊆G.neighborFinset x by
      intro w hw
      rcases mem_insert.mp hw with e|e
      · exact e.symm ▸ zz
      · exact (mem_singleton.mp e).symm ▸ hy)
    rw [card_pair zny,nbh] at lim
    omega
  have z3 : G.degree z≠3 := fun e=>absent (full G z (by omega) x zne).symm
  have h : G.degree z∈([3,3,3,1] : List ℕ) := p.mem_iff.mp (deg_mem G z)
  have z1 : G.degree z=1 := by simpa [z3] using h
  have count := degree_one_count G
  rw [p.count_eq 1] at count
  have fail := card_le_card (show ({z,x} : Finset V)⊆univ.filter (fun v=>G.degree v=1) by
    intro w hw
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hw with e|e
    · exact e.symm ▸ z1
    · exact (mem_singleton.mp e).symm ▸ hx)
  rw [card_pair zne,count] at fail
  exact (by decide : ¬2≤([3,3,3,1] : List ℕ).count 1) fail

theorem row1816_connected (n2 : 2≤Fintype.card V) (con : G.Connected)
    (cog : Cograph G) (deg : ∀ v,G.degree v≤3) : diameter G≤residue G := by
  have n6 := subcubic_order G n2 con cog deg
  have bound : diameter G≤2 := Finset.sup_le (fun x _=>Finset.sup_le (fun y _=>dist_le_two G n2 con cog x y))
  by_cases large : 2≤residue G
  · exact bound.trans large
  have values (d : ℕ) (hd : d∈degreeList G) : 1≤d ∧ d≤3 := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hd
    obtain ⟨A,y,hx,hy,cross⟩ := join_at G n2 con cog x
    have hy' : y∈G.neighborFinset x := (G.mem_neighborFinset x y).mpr (cross x y hx hy)
    exact ⟨card_pos.mpr ⟨y,hy'⟩,deg x⟩
  have p := SmallResidue.degree_list_exception (degreeList G) (by simpa [list_len] using n2)
    (by simpa [list_len] using n6) values (by
      intro d hd
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hd
      rw [list_len]
      exact G.degree_lt_card_verts x) (degrees_even G) (by exact Nat.lt_of_not_ge large)
  have complete : ∀ x y,x≠y→G.Adj x y := by
    rcases p with p|p|p|p
    · exact family_complete G 1 p (by simp) (by simpa [list_len] using p.length_eq)
    · exact family_complete G 2 p (by simp) (by simpa [list_len] using p.length_eq)
    · exact (impossible_3331 G p).elim
    · exact family_complete G 3 p (by simp) (by simpa [list_len] using p.length_eq)
  have diam1 : diameter G≤1 := by
    apply Finset.sup_le
    intro x _
    apply Finset.sup_le
    intro y _
    by_cases e : x=y
    · subst y
      simp
    · rw [dist_eq_one_iff_adj.mpr (complete x y e)]
  have rpos := SmallResidue.residue_nonempty (degreeList G) (by
    have h := list_len G
    intro eq
    simp [eq] at h
    omega) (by
      intro d hd
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hd
      rw [list_len]
      exact G.degree_lt_card_verts x)
  exact diam1.trans rpos

/-- GraphCalc omits the disconnected numerical value. -/
noncomputable def onConnected : Option ℕ := by classical
  exact if G.Connected then some (diameter G) else none

theorem row1816 (n2 : 2≤Fintype.card V) (cog : Cograph G) (deg : ∀ v,G.degree v≤3)
    {d : ℕ} (hd : onConnected G=some d) : d≤residue G := by
  classical
  unfold onConnected at hd
  split at hd
  · rename_i con
    cases hd
    exact row1816_connected G n2 con cog deg
  · contradiction

/-- The infinity wrapper, if treated as a value, gives a disconnected counterexample. -/
noncomputable def sourceDiameter : WithTop ℕ := by classical
  exact if G.Connected then ((diameter G : ℕ) : WithTop ℕ) else ⊤

theorem wrapper_counterexample :
    let H : SimpleGraph (Fin 2) := ⊥
    2≤Fintype.card (Fin 2) ∧ Cograph H ∧ (∀v,H.degree v≤3) ∧
    ¬ sourceDiameter H≤(residue H : WithTop ℕ) := by
  dsimp only
  refine ⟨by decide,?_,(fun v=>by simp [bot_degree]),?_⟩
  · rintro ⟨f,h⟩
    exact ((h 0 1).mpr (by decide) : (⊥ : SimpleGraph (Fin 2)).Adj (f 0) (f 1))
  · rw [sourceDiameter,if_neg SimpleGraph.not_connected_bot]
    exact WithTop.not_top_le_coe _

#print axioms row1816
#print axioms wrapper_counterexample
end CographResidue1816
