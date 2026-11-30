import CardinalityPrivateEdgeBoard
import Mathlib.Data.Fintype.Sigma

namespace UnionClosedBoundary
open Finset

abbrev MultiVertex {k : ℕ} (size : Fin k→ℕ) := Σ i : Fin k, Fin (size i)
abbrev MultiPartPair (k : ℕ) := {p : Fin k × Fin k // p.1<p.2}
abbrev MultiEdge {k : ℕ} (size : Fin k→ℕ) :=
  {p : MultiVertex size × MultiVertex size // p.1.1<p.2.1}
abbrev MultiCoordinate {k : ℕ} (size : Fin k→ℕ) := MultiVertex size ⊕ MultiEdge size

def multiEndpoints {k : ℕ} {size : Fin k→ℕ} (e : MultiEdge size) : Finset (MultiVertex size) :=
  {e.val.1,e.val.2}

def multi_part {k : ℕ} {size : Fin k→ℕ} (S : Finset (MultiVertex size)) (i : Fin k) :
    Finset (Fin (size i)) := univ.filter (fun x => Sigma.mk i x∈S)

def multi_selection {k : ℕ} {size : Fin k→ℕ} (A : ∀ i,Finset (Fin (size i))) :
    Finset (MultiVertex size) := (univ : Finset (Fin k)).sigma A

@[simp] theorem multi_mem_part {k : ℕ} {size : Fin k→ℕ} (S : Finset (MultiVertex size))
    (i : Fin k) (x : Fin (size i)) : x∈multi_part S i ↔ Sigma.mk i x∈S := by simp [multi_part]

@[simp] theorem multi_mem_selection {k : ℕ} {size : Fin k→ℕ} (A : ∀ i,Finset (Fin (size i)))
    (i : Fin k) (x : Fin (size i)) : Sigma.mk i x∈multi_selection A ↔ x∈A i := by simp [multi_selection]

private theorem multi_mem_selection_vertex {k : ℕ} {size : Fin k→ℕ}
    (A : ∀ i,Finset (Fin (size i))) (x : MultiVertex size) :
    x∈multi_selection A ↔ x.2∈A x.1 := by
  obtain ⟨i,x⟩ := x
  exact multi_mem_selection A i x

@[simp] theorem multi_part_selection {k : ℕ} {size : Fin k→ℕ} (A : ∀ i,Finset (Fin (size i)))
    (i : Fin k) : multi_part (multi_selection A) i=A i := by ext x; simp

@[simp] theorem multi_selection_parts {k : ℕ} {size : Fin k→ℕ} (S : Finset (MultiVertex size)) :
    multi_selection (multi_part S)=S := by
  ext x
  obtain ⟨i,u⟩ := x
  simp

theorem multi_selection_mono {k : ℕ} {size : Fin k→ℕ}
    (A B : ∀ i,Finset (Fin (size i))) (m : ∀ i,A i⊆B i) : multi_selection A⊆multi_selection B := by
  rintro ⟨i,x⟩ h
  simpa only [multi_mem_selection] using m i ((multi_mem_selection A i x).mp h)

def multi_active {k : ℕ} {size : Fin k→ℕ} (S : Finset (MultiVertex size)) : Finset (Fin k) :=
  univ.filter (fun i => (multi_part S i).card<size i)

private theorem multi_active_witness {k : ℕ} {size : Fin k→ℕ} (S : Finset (MultiVertex size))
    (i : Fin k) (active : i∈multi_active S) : ∃ y : Fin (size i), Sigma.mk i y∉S := by
  by_contra! h
  have full : multi_part S i=(univ:Finset (Fin (size i))) := by ext y; simp [h y]
  have c := (mem_filter.mp active).2
  simp [full] at c

private theorem multi_vertex_active {k : ℕ} {size : Fin k→ℕ}
    (S : Finset (MultiVertex size)) (x : MultiVertex size) (h : x∉S) : x.1∈multi_active S := by
  obtain ⟨i,x⟩ := x
  simp only [multi_active,mem_filter,mem_univ,true_and]
  have R : (multi_part S i) ⊂ (univ:Finset (Fin (size i))) := by
    apply Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,?_⟩
    intro e
    exact h ((multi_mem_part S i x).mp (e.symm ▸ mem_univ x))
  simpa using card_lt_card R

private theorem multi_endpoints_disjoint_iff {k : ℕ} {size : Fin k→ℕ}
    (S : Finset (MultiVertex size)) (e : MultiEdge size) :
    Disjoint (multiEndpoints e) S ↔ e.val.1∉S ∧ e.val.2∉S := by
  rw [disjoint_left]
  simp only [multiEndpoints,mem_insert,mem_singleton]
  constructor
  · intro h
    exact ⟨h (Or.inl rfl),h (Or.inr rfl)⟩
  · rintro ⟨a,b⟩ x (rfl|rfl)
    · exact a
    · exact b

theorem multi_state_recoverable {k : ℕ} {size : Fin k→ℕ}
    (S : Finset (MultiVertex size)) (many : 2≤(multi_active S).card) :
    privateEdgeRecoverable multiEndpoints S := by
  intro x xS
  obtain ⟨i,x⟩ := x
  have iA : i∈multi_active S := multi_vertex_active S ⟨i,x⟩ xS
  have notSub : ¬multi_active S⊆{i} := by
    intro sub
    have h := card_le_card sub
    simp only [card_singleton] at h
    omega
  obtain ⟨j,jA,ne⟩ := not_subset.mp notSub
  have neq : j≠i := mem_singleton.not.mp ne
  obtain ⟨y,yS⟩ := multi_active_witness S j jA
  rcases lt_or_gt_of_ne neq with ji|ij
  · let e : MultiEdge size := ⟨(⟨j,y⟩,⟨i,x⟩),ji⟩
    exact ⟨e,mem_insert.mpr (Or.inr (mem_singleton_self _)),(multi_endpoints_disjoint_iff S e).mpr ⟨yS,xS⟩⟩
  · let e : MultiEdge size := ⟨(⟨i,x⟩,⟨j,y⟩),ij⟩
    exact ⟨e,mem_insert_self _ _,(multi_endpoints_disjoint_iff S e).mpr ⟨xS,yS⟩⟩

theorem multi_state_all_edges {k : ℕ} {size : Fin k→ℕ}
    (S : Finset (MultiVertex size)) (few : (multi_active S).card<2) :
    privateEdgeTouched multiEndpoints S=univ := by
  classical
  ext e
  simp only [privateEdgeTouched,mem_filter,mem_univ,true_and,iff_true]
  by_contra h
  have d : Disjoint (multiEndpoints e) S := by
    rw [disjoint_left]
    exact fun x a b => h ⟨x,mem_inter.mpr ⟨a,b⟩⟩
  obtain ⟨u,v⟩ := (multi_endpoints_disjoint_iff S e).mp d
  have sub : {e.val.1.1,e.val.2.1}⊆multi_active S := by
    intro i hi
    rcases mem_insert.mp hi with rfl|eq
    · exact multi_vertex_active S e.val.1 u
    · exact (mem_singleton.mp eq).symm ▸ multi_vertex_active S e.val.2 v
  have ct := card_le_card sub
  rw [card_insert_of_notMem (by simp [ne_of_lt e.property]),card_singleton] at ct
  omega

def multi_edge_fiber_equiv {k : ℕ} (size : Fin k→ℕ) :
    MultiEdge size ≃ Σ p : MultiPartPair k,Fin (size p.val.1) × Fin (size p.val.2) where
  toFun e := ⟨⟨(e.val.1.1,e.val.2.1),e.property⟩,(e.val.1.2,e.val.2.2)⟩
  invFun p := ⟨(⟨p.1.val.1,p.2.1⟩,⟨p.1.val.2,p.2.2⟩),p.1.property⟩
  left_inv := by rintro ⟨⟨⟨i,x⟩,⟨j,y⟩⟩,h⟩; rfl
  right_inv := by rintro ⟨⟨⟨i,j⟩,h⟩,⟨x,y⟩⟩; rfl

theorem multi_edge_count {k : ℕ} (size : Fin k→ℕ) :
    Fintype.card (MultiEdge size)=∑ p : MultiPartPair k,size p.val.1*size p.val.2 := by
  classical
  rw [Fintype.card_congr (multi_edge_fiber_equiv size),Fintype.card_sigma]
  simp

def multi_unselected_edge_equiv {k : ℕ} {size : Fin k→ℕ}
    (A : ∀ i,Finset (Fin (size i))) :
    {e : MultiEdge size // e.val.1∉multi_selection A ∧ e.val.2∉multi_selection A} ≃
      Σ p : MultiPartPair k,{x : Fin (size p.val.1) // x∉A p.val.1} ×
        {y : Fin (size p.val.2) // y∉A p.val.2} where
  toFun e := ⟨⟨(e.val.val.1.1,e.val.val.2.1),e.val.property⟩,
    (⟨e.val.val.1.2,by simpa only [multi_mem_selection_vertex] using e.property.1⟩,
      ⟨e.val.val.2.2,by simpa only [multi_mem_selection_vertex] using e.property.2⟩)⟩
  invFun p := ⟨⟨(⟨p.1.val.1,p.2.1.val⟩,⟨p.1.val.2,p.2.2.val⟩),p.1.property⟩,
    ⟨by simpa only [multi_mem_selection] using p.2.1.property,
     by simpa only [multi_mem_selection] using p.2.2.property⟩⟩
  left_inv := by rintro ⟨⟨⟨⟨i,x⟩,⟨j,y⟩⟩,h⟩,hs⟩; rfl
  right_inv := by rintro ⟨⟨⟨i,j⟩,h⟩,⟨⟨x,hx⟩,⟨y,hy⟩⟩⟩; rfl

private theorem multi_unselected_part_card {m : ℕ} (A : Finset (Fin m)) :
    Fintype.card {x : Fin m // x∉A}=m-A.card := by
  classical
  let L := (univ:Finset (Fin m))\A
  have eq : {x : Fin m // x∉A} ≃ ↥L :=
    Equiv.subtypeEquivRight (fun x => by simp [L])
  rw [Fintype.card_congr eq,Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]

theorem multi_missing_count {k : ℕ} {size : Fin k→ℕ} (A : ∀ i,Finset (Fin (size i))) :
    Fintype.card (MultiEdge size)-(privateEdgeTouched multiEndpoints (multi_selection A)).card =
      ∑ p : MultiPartPair k,(size p.val.1-(A p.val.1).card)*(size p.val.2-(A p.val.2).card) := by
  classical
  let S := multi_selection A
  let M := (univ:Finset (MultiEdge size)).filter (fun e => ¬(multiEndpoints e∩S).Nonempty)
  have byCard : M.card=Fintype.card {e : MultiEdge size // e.val.1∉S ∧ e.val.2∉S} := by
    have eq : {e : MultiEdge size // e.val.1∉S ∧ e.val.2∉S} ≃ ↥M :=
      Equiv.subtypeEquivRight (fun e => by
        rw [←multi_endpoints_disjoint_iff]
        simp [M,disjoint_iff_inter_eq_empty])
    rw [Fintype.card_congr eq,Fintype.card_coe]
  have comp := card_filter_add_card_filter_not (s := (univ:Finset (MultiEdge size)))
    (p := fun e => (multiEndpoints e∩S).Nonempty)
  change (privateEdgeTouched multiEndpoints S).card+M.card=(univ:Finset (MultiEdge size)).card at comp
  rw [card_univ] at comp
  change Fintype.card (MultiEdge size)-(privateEdgeTouched multiEndpoints S).card=_
  rw [←comp,Nat.add_sub_cancel_left,byCard,Fintype.card_congr (multi_unselected_edge_equiv A),Fintype.card_sigma]
  simp only [Fintype.card_prod,multi_unselected_part_card]

theorem multi_selection_card {k : ℕ} {size : Fin k→ℕ} (A : ∀ i,Finset (Fin (size i))) :
    (multi_selection A).card=∑ i,(A i).card := by simp [multi_selection,card_sigma]

theorem multi_vertex_count {k : ℕ} (size : Fin k→ℕ) : Fintype.card (MultiVertex size)=∑ i,size i := by
  simp [MultiVertex,Fintype.card_sigma]

#print axioms multi_missing_count
#print axioms multi_state_recoverable
#print axioms multi_state_all_edges
#print axioms multi_edge_count
end UnionClosedBoundary
