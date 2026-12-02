import ClawCographForcing

/-! Complete bipartite graphs satisfy the two-unit connected zero /
ordinary two-forcing gap, even if a side is a single vertex. -/
namespace PlanarComplementForcing.TwoSides
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def BipartiteComplete (label : V→Bool) : Prop := ∀a b,G.Adj a b ↔ label a≠label b

def side (label : V→Bool) (b : Bool) : Finset V :=
  univ.filter (fun x=>label x=b)

theorem mem_side (label : V→Bool) (b : Bool) (x : V) : x∈side label b ↔ label x=b := by simp [side]

theorem trianglefree_complete (d : ∃ a b,¬Gᶜ.Reachable a b)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c) :
    ∃ label : V→Bool,BipartiteComplete G label ∧ ∃ x y,label x=true ∧ label y=false := by
  classical
  obtain ⟨a,b,ab⟩ := d
  let label (x : V) : Bool := decide (Gᶜ.Reachable a x)
  refine ⟨label,?_,a,b,by simp [label],by simp [label,ab]⟩
  intro u v
  by_cases hu : Gᶜ.Reachable a u <;> by_cases hv : Gᶜ.Reachable a v
  · have bu : G.Adj b u := cross_adj G (fun h=>ab (hu.trans h.symm))
    have bv : G.Adj b v := cross_adj G (fun h=>ab (hv.trans h.symm))
    simp [label,hu,hv,tri b u v bu bv]
  · have uv : G.Adj u v := cross_adj G (fun h=>hv (hu.trans h))
    simp [label,hu,hv,uv]
  · have uv : G.Adj u v := cross_adj G (fun h=>hu (hv.trans h.symm))
    simp [label,hu,hv,uv]
  · have au := cross_adj G hu
    have av := cross_adj G hv
    simp [label,hu,hv,tri a u v au av]

theorem white_side_bound {label : V→Bool} (co : BipartiteComplete G label)
    (k : ℕ) {S : Finset V} (force : TriangleForcing.Forces G k S) (b : Bool) :
    ((side label b)\S).card≤k := by
  classical
  let W := (side label b)\S
  let X := (univ : Finset V)\W
  change W.card≤k
  by_contra! h
  have WX {v : V} (w : v∈W) : v∉X := fun z=>(mem_sdiff.mp z).2 w
  have other {v : V} (w : v∉X) : v∈W := by
    by_contra e
    exact w (mem_sdiff.mpr ⟨mem_univ _,e⟩)
  have ws {v : V} (p : v∈W) : label v=b := (mem_side label b v).mp (mem_sdiff.mp p).1
  have SX : S⊆X := fun v hv=>mem_sdiff.mpr ⟨mem_univ _,fun p=>(mem_sdiff.mp p).2 hv⟩
  have stable : TriangleForcing.Stable G k X := by
    intro u uX le v vN
    by_contra vX
    have uv := (co u v).mp ((G.mem_neighborFinset u v).mp vN)
    have ub : label u≠b := fun eq=>uv (eq.trans (ws (other vX)).symm)
    have sub : W⊆(G.neighborFinset u)\X := by
      intro w hw
      have edge := (co u w).mpr (fun e=>ub (e.trans (ws hw)))
      exact mem_sdiff.mpr ⟨(G.mem_neighborFinset u w).mpr edge,WX hw⟩
    exact Nat.not_lt_of_ge ((card_le_card sub).trans le) h
  have all := force X SX stable
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<W.card by omega)
  exact WX hv (all.symm ▸ mem_univ v)

private theorem side_partition (label : V→Bool) (S : Finset V) :
    (side label false\S).card + (side label true\S).card =
      ((univ : Finset V)\S).card := by
  have dj : Disjoint (side label false\S) (side label true\S) :=
    Finset.disjoint_left.mpr (fun x a b=>by
      have l := (mem_side label false x).mp (mem_sdiff.mp a).1
      have r := (mem_side label true x).mp (mem_sdiff.mp b).1
      rw [l] at r
      contradiction)
  have cover : (side label false\S)∪(side label true\S)=(univ : Finset V)\S := by
    ext x
    cases h : label x <;> simp [mem_side,h,mem_sdiff]
  rw [←card_union_of_disjoint dj,cover]

private theorem pick_two (label : V→Bool) (b : Bool) (h : 2≤(side label b).card) :
    ∃ a c : V,a≠c ∧ label a=b ∧ label c=b := by
  obtain ⟨T,sub,card⟩ := exists_subset_card_eq h
  obtain ⟨a,c,ne,eq⟩ := card_eq_two.mp card
  exact ⟨a,c,ne,(mem_side label b a).mp (sub (eq.symm ▸ mem_insert_self _ _)),
    (mem_side label b c).mp (sub (eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)))⟩

private theorem seed_two {label : V→Bool} (H : BipartiteComplete G label)
    (l : 2≤(side label false).card) (r : 2≤(side label true).card) :
    ∃ S : Finset V,ConnectedForces G S ∧ S.card=Fintype.card V-2 := by
  obtain ⟨a,b,ab,aL,bL⟩ := pick_two label false l
  obtain ⟨v,d,vd,vR,dR⟩ := pick_two label true r
  let S := (univ : Finset V)\{b,d}
  have ab' : ¬G.Adj a b := fun e=>(H a b).mp e (aL.trans bL.symm)
  have cross {u w : V} (h : label u=false) (j : label w=true) : G.Adj u w :=
    (H u w).mpr (fun e=>by rw [h,j] at e; contradiction)
  have av : G.Adj a v := cross aL vR
  have bv : G.Adj b v := cross bL vR
  have ad : G.Adj a d := cross aL dR
  have bd : G.Adj b d := cross bL dR
  have aS : a∈S := by simp [S,ab,ad.ne]
  have vS : v∈S := by simp [S,bv.ne.symm,vd]
  have con : (G.induce (S : Set V)).Connected := by
    apply two_centers G aS vS av
    intro x _
    cases h : label x
    · exact Or.inr (Or.inr (cross h vR).symm)
    · exact Or.inr (Or.inl (cross aL h))
  exact two_white_schedule G ab ad bd.ne ab' bv.symm (fun _ _=>vS) con

private theorem maxdegree_bound : G.maxDegree≤Fintype.card V-1 := by
  apply G.maxDegree_le_of_forall_degree_le
  intro v
  have sub : G.neighborFinset v⊆(univ : Finset V).erase v := by
    intro u hu
    exact mem_erase.mpr ⟨((G.mem_neighborFinset v u).mp hu).ne.symm,mem_univ _⟩
  simpa [card_neighborFinset_eq_degree] using card_le_card sub

theorem normalized_general [Nontrivial V] {label : V→Bool}
    (H : BipartiteComplete G label) (sides : ∃ x y,label x=true ∧ label y=false) :
    number G≤numberTwo G+2 := by
  obtain ⟨x,y,hx,hy⟩ := sides
  let A : Set ℕ := {n | ∃ S : Finset V,TriangleForcing.Forces G 2 S ∧ S.card=n}
  have all : TriangleForcing.Forces G 2 univ := fun X h _=>eq_univ_of_forall (fun v=>h (mem_univ v))
  obtain ⟨S,hS,size⟩ := Nat.sInf_mem (s:=A) ⟨_,univ,all,rfl⟩
  change S.card=numberTwo G at size
  have L := white_side_bound G H 2 hS false
  have R := white_side_bound G H 2 hS true
  have sum := side_partition label S
  have count := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at count
  by_cases both : 2≤(side label false).card ∧ 2≤(side label true).card
  · obtain ⟨T,ht,t⟩ := seed_two G H both.1 both.2
    have z : number G≤T.card := Nat.sInf_le
      (s:={n | ∃ S : Finset V,ConnectedForces G S ∧ S.card=n}) ⟨T,ht,rfl⟩
    omega
  · have single : ∃ a,Universal G a ∧
        (((univ : Finset V)\S)).card≤3 := by
      by_cases small : (side label false).card≤1
      · have lb := (card_le_card (sdiff_subset (s:=side label false) (t:=S))).trans small
        refine ⟨y,?_,by omega⟩
        intro a ah
        apply (H y a).mpr
        intro eq
        have A : a∈side label false := (mem_side label false a).mpr (eq.symm.trans hy)
        have Y : y∈side label false := (mem_side label false y).mpr hy
        exact ah (card_le_one.mp small a A y Y)
      · have small' : (side label true).card≤1 := by omega
        have lb := (card_le_card (sdiff_subset (s:=side label true) (t:=S))).trans small'
        refine ⟨x,?_,by omega⟩
        intro a ah
        apply (H x a).mpr
        intro eq
        have A : a∈side label true := (mem_side label true a).mpr (eq.symm.trans hx)
        have X : x∈side label true := (mem_side label true x).mpr hx
        exact ah (card_le_one.mp small' a A x X)
    obtain ⟨a,aU,h3⟩ := single
    obtain ⟨T,hT,Tle⟩ := universal_set G aU
    have z : number G≤T.card := Nat.sInf_le
      (s:={n | ∃ S : Finset V,ConnectedForces G S ∧ S.card=n}) ⟨T,hT,rfl⟩
    have bound := maxdegree_bound G
    omega

theorem normalized_879 [Nontrivial V] (conn : G.Connected) (cograph : CographBurning.Cograph G)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c) : number G≤numberTwo G+2 := by
  obtain ⟨lab,h,sides⟩ := trianglefree_complete G (CographBurning.complement_disconnected conn cograph) tri
  exact normalized_general G h sides

#print axioms normalized_879
end PlanarComplementForcing.TwoSides
