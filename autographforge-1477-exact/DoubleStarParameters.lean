import DoubleStarSpine

open Finset SimpleGraph ClawFreeTree DoubleStarSpine
open private matching_le_any_cover from ExactPathMatchingCover
open scoped Sym2 BigOperators

namespace DoubleStarSpine
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def center {k : ℕ} (l : Leaf k) : V k := .inl (attach l)

theorem center_inj (k : ℕ) : Function.Injective (@center k) :=
  fun _ _ e=>attach_inj k (Sum.inl.inj e)

def centers (k : ℕ) : Finset (V k) := univ.map ⟨center,center_inj k⟩

theorem center_mem {k : ℕ} (l : Leaf k) : center l∈centers k :=
  mem_map.mpr ⟨l,mem_univ _,rfl⟩

theorem centers_card (k : ℕ) : (centers k).card=2*k := by
  simp [centers,Fintype.card_prod,Nat.mul_comm]

theorem attach_mod {k : ℕ} (l : Leaf k) :
    (attach l).val%4=1 ∨ (attach l).val%4=2 := by
  cases b : l.2 <;> simp [attach,b]

theorem spine_center_iff {k : ℕ} (v : Spine k) :
    (.inl v : V k)∈centers k ↔ v.val%4=1 ∨ v.val%4=2 := by
  constructor
  · intro h
    obtain ⟨l,_,e⟩ := mem_map.mp h
    have eq : attach l=v := Sum.inl.inj e
    exact eq ▸ attach_mod l
  · intro h
    let j : Fin k := ⟨v.val/4,by have := v.isLt; omega⟩
    obtain a|a := h
    · have e : center (j,false)=(.inl v : V k) := congrArg Sum.inl (Fin.ext (by
        change 4*(v.val/4)+1=v.val
        omega))
      exact e ▸ center_mem (j,false)
    · have e : center (j,true)=(.inl v : V k) := congrArg Sum.inl (Fin.ext (by
        change 4*(v.val/4)+2=v.val
        omega))
      exact e ▸ center_mem (j,true)

theorem centers_total (k : ℕ) : CompleteCycle.TotalDominates (G k) (centers k) := by
  intro v
  cases v with
  | inr a => exact ⟨center a,center_mem a,rfl⟩
  | inl a =>
    have u := a.isLt
    have rem : a.val%4=0 ∨ a.val%4=1 ∨ a.val%4=2 ∨ a.val%4=3 := by omega
    rcases rem with r|r|r|r
    · let b : Spine k := ⟨a.val+1,by omega⟩
      exact ⟨.inl b,(spine_center_iff b).mpr (Or.inl (by change (a.val+1)%4=1; omega)),pathGraph_adj.mpr (Or.inl rfl)⟩
    · let b : Spine k := ⟨a.val+1,by omega⟩
      exact ⟨.inl b,(spine_center_iff b).mpr (Or.inr (by change (a.val+1)%4=2; omega)),pathGraph_adj.mpr (Or.inl rfl)⟩
    · let b : Spine k := ⟨a.val-1,by omega⟩
      exact ⟨.inl b,(spine_center_iff b).mpr (Or.inl (by change (a.val-1)%4=1; omega)),pathGraph_adj.mpr (Or.inr (by change a.val-1+1=a.val; omega))⟩
    · let b : Spine k := ⟨a.val-1,by omega⟩
      exact ⟨.inl b,(spine_center_iff b).mpr (Or.inr (by change (a.val-1)%4=2; omega)),pathGraph_adj.mpr (Or.inr (by change a.val-1+1=a.val; omega))⟩

theorem centers_forced {k : ℕ} {D : Finset (V k)}
    (td : CompleteCycle.TotalDominates (G k) D) : centers k⊆D := by
  intro v hv
  obtain ⟨a,_,e⟩ := mem_map.mp hv
  obtain ⟨u,um,adj⟩ := td (.inr a)
  cases u with
  | inl b =>
    have eq : b=attach a := adj
    have e' : center a=v := e
    rw [←e']
    change (.inl (attach a) : V k)∈D
    rw [←eq]
    exact um
  | inr b => exact False.elim adj

theorem total_exact (k : ℕ) : CompleteCycle.totalNumber (G k)=2*k := by
  have ex : {j : ℕ | ∃ D : Finset (V k),CompleteCycle.TotalDominates (G k) D ∧ D.card=j}.Nonempty :=
    ⟨_,centers k,centers_total k,rfl⟩
  have u : CompleteCycle.totalNumber (G k)≤(centers k).card :=
    Nat.sInf_le ⟨centers k,centers_total k,rfl⟩
  have e := centers_card k
  obtain ⟨D,td,dc⟩ := Nat.sInf_mem ex
  change D.card=CompleteCycle.totalNumber (G k) at dc
  have lb := card_le_card (centers_forced td)
  omega

abbrev Join (k : ℕ) := Fin (k-1)
abbrev Slot (k : ℕ) := Leaf k ⊕ Join k

def rightAt {k : ℕ} (i : Join k) : Spine k := ⟨4*i.val+3,by have := i.isLt; omega⟩
def leftNext {k : ℕ} (i : Join k) : Spine k := ⟨4*i.val+4,by have := i.isLt; omega⟩

def blockEdge {k : ℕ} : Slot k→Finset (V k)
  | .inl a => {center a,.inr a}
  | .inr j => {.inl (rightAt j),.inl (leftNext j)}

theorem edge_member {k : ℕ} (j : Slot k) : blockEdge j∈MatchingTotal.edges (G k) := by
  cases j with
  | inl a =>
    exact mem_image.mpr ⟨s(center a,Sum.inr a),(G k).mem_edgeFinset.mpr rfl,Sym2.toFinset_mk_eq⟩
  | inr b =>
    have h : (pathGraph (4*k)).Adj (rightAt b) (leftNext b) :=
      pathGraph_adj.mpr (Or.inl (by simp [rightAt,leftNext,Nat.add_assoc]))
    exact mem_image.mpr ⟨s(Sum.inl (rightAt b),Sum.inl (leftNext b)),(G k).mem_edgeFinset.mpr h,Sym2.toFinset_mk_eq⟩

private theorem right_inj (k : ℕ) : Function.Injective (@rightAt k) := by
  intro a b e
  have x := congrArg Fin.val e
  change 4*a.val+3=4*b.val+3 at x
  exact Fin.ext (by omega)

private theorem left_inj (k : ℕ) : Function.Injective (@leftNext k) := by
  intro a b e
  have x := congrArg Fin.val e
  change 4*a.val+4=4*b.val+4 at x
  exact Fin.ext (by omega)

private theorem right_ne_left {k : ℕ} (a b : Join k) : rightAt a≠leftNext b := by
  intro e
  have x := congrArg Fin.val e
  change 4*a.val+3=4*b.val+4 at x
  omega

private theorem attach_ne_right {k : ℕ} (a : Leaf k) (b : Join k) : attach a≠rightAt b := by
  intro e
  have h := attach_mod a
  rw [e] at h
  change (4*b.val+3)%4=1 ∨ (4*b.val+3)%4=2 at h
  omega

private theorem attach_ne_left {k : ℕ} (a : Leaf k) (b : Join k) : attach a≠leftNext b := by
  intro e
  have h := attach_mod a
  rw [e] at h
  change (4*b.val+4)%4=1 ∨ (4*b.val+4)%4=2 at h
  omega

theorem index_of_overlap {k : ℕ} {a b : Slot k} {v : V k}
    (va : v∈blockEdge a) (vb : v∈blockEdge b) : a=b := by
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      simp only [blockEdge,mem_insert,mem_singleton,center] at va vb
      rcases va with va|va <;> rcases vb with vb|vb
      · exact congrArg Sum.inl (attach_inj k (Sum.inl.inj (va.symm.trans vb)))
      · cases va.symm.trans vb
      · cases va.symm.trans vb
      · exact congrArg Sum.inl (Sum.inr.inj (va.symm.trans vb))
    | inr b =>
      simp only [blockEdge,mem_insert,mem_singleton,center] at va vb
      rcases va with va|va <;> rcases vb with vb|vb
      · exact (attach_ne_right a b (Sum.inl.inj (va.symm.trans vb))).elim
      · exact (attach_ne_left a b (Sum.inl.inj (va.symm.trans vb))).elim
      · cases va.symm.trans vb
      · cases va.symm.trans vb
  | inr a =>
    cases b with
    | inl b =>
      simp only [blockEdge,mem_insert,mem_singleton,center] at va vb
      rcases va with va|va <;> rcases vb with vb|vb
      · exact (attach_ne_right b a (Sum.inl.inj (vb.symm.trans va))).elim
      · cases va.symm.trans vb
      · exact (attach_ne_left b a (Sum.inl.inj (vb.symm.trans va))).elim
      · cases va.symm.trans vb
    | inr b =>
      simp only [blockEdge,mem_insert,mem_singleton] at va vb
      rcases va with va|va <;> rcases vb with vb|vb
      · exact congrArg Sum.inr (right_inj k (Sum.inl.inj (va.symm.trans vb)))
      · exact (right_ne_left a b (Sum.inl.inj (va.symm.trans vb))).elim
      · exact (right_ne_left b a (Sum.inl.inj (vb.symm.trans va))).elim
      · exact congrArg Sum.inr (left_inj k (Sum.inl.inj (va.symm.trans vb)))

theorem edge_nonempty {k : ℕ} (a : Slot k) : (blockEdge a).Nonempty := by
  cases a <;> exact ⟨_,mem_insert_self _ _⟩

theorem edge_inj (k : ℕ) : Function.Injective (@blockEdge k) := by
  intro a b e
  obtain ⟨v,va⟩ := edge_nonempty a
  exact index_of_overlap va (e ▸ va)

theorem matching_lower (k : ℕ) : 2*k+(k-1)≤matchingNumber (G k) := by
  let M := univ.map ⟨blockEdge,edge_inj k⟩
  have mc : M.card=2*k+(k-1) := by simp [M,Fintype.card_sum,Fintype.card_prod,Nat.mul_comm]
  have edges : M⊆MatchingTotal.edges (G k) := by
    intro e h
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    exact edge_member i
  have pairwise : MatchingTotal.Matching M := by
    intro a ha b hb ne
    obtain ⟨i,_,rfl⟩ := mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := mem_map.mp hb
    apply Finset.disjoint_left.mpr
    intro v vi vj
    exact ne (congrArg blockEdge (index_of_overlap vi vj))
  have bd : BddAbove {m : ℕ | ∃ M : MatchingTotal.Family (V k),
    M⊆MatchingTotal.edges (G k) ∧ MatchingTotal.Matching M ∧ M.card=m} := by
    refine ⟨(MatchingTotal.edges (G k)).card,?_⟩
    rintro m ⟨S,sub,_,rfl⟩
    exact card_le_card sub
  exact le_csSup bd ⟨M,edges,pairwise,mc⟩

def jointCover (k : ℕ) : Finset (V k) :=
  univ.map ⟨fun i=>.inl (rightAt i),fun _ _ e=>right_inj k (Sum.inl.inj e)⟩

theorem joint_cover_mem {k : ℕ} (i : Join k) : (.inl (rightAt i) : V k)∈jointCover k :=
  mem_map.mpr ⟨i,mem_univ _,rfl⟩

theorem cover_bound (k : ℕ) : ∃ C : Finset (V k),Covers (G k) C ∧ C.card=2*k+(k-1) := by
  let C := centers k∪jointCover k
  have dis : Disjoint (centers k) (jointCover k) := by
    apply Finset.disjoint_left.mpr
    intro v ca cb
    obtain ⟨a,_,e⟩ := mem_map.mp ca
    obtain ⟨b,_,f⟩ := mem_map.mp cb
    exact attach_ne_right a b (Sum.inl.inj (e.trans f.symm))
  have size : C.card=2*k+(k-1) := by
    unfold C
    rw [card_union_of_disjoint dis,centers_card]
    simp [jointCover]
  refine ⟨C,?_,size⟩
  have forward {a b : Spine k} (ab : a.val+1=b.val) :
      (.inl a : V k)∈C ∨ (.inl b : V k)∈C := by
    have options : a.val%4=0 ∨ a.val%4=1 ∨ a.val%4=2 ∨ a.val%4=3 := by omega
    rcases options with a0|a1|a2|a3
    · exact Or.inr (mem_union_left _ ((spine_center_iff b).mpr (Or.inl (by omega))))
    · exact Or.inl (mem_union_left _ ((spine_center_iff a).mpr (Or.inl a1)))
    · exact Or.inl (mem_union_left _ ((spine_center_iff a).mpr (Or.inr a2)))
    · have bl := b.isLt
      let i : Join k := ⟨a.val/4,by omega⟩
      have r : rightAt i=a := Fin.ext (by change 4*(a.val/4)+3=a.val; omega)
      exact Or.inl (mem_union_right _ (r ▸ joint_cover_mem i))
  intro x y e
  cases x with
  | inl x =>
    cases y with
    | inl y => rcases pathGraph_adj.mp e with a|b
               · exact forward a
               · exact (forward b).symm
    | inr y =>
      have z : x=attach y := e
      subst x
      exact Or.inl (mem_union_left _ (center_mem y))
  | inr x =>
    cases y with
    | inl y =>
      have z : y=attach x := e
      subst y
      exact Or.inr (mem_union_left _ (center_mem x))
    | inr y => exact False.elim e

theorem matching_exact (k : ℕ) : matchingNumber (G k)=2*k+(k-1) := by
  obtain ⟨C,cv,sc⟩ := cover_bound k
  exact le_antisymm (sc ▸ matching_le_any_cover (G k) cv) (matching_lower k)

#print axioms total_exact
#print axioms matching_exact
end DoubleStarSpine
