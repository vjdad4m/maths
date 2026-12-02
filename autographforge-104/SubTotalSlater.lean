import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat

namespace SubTotalSlater
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def SlaterWitness (S : Finset V) : Prop :=
  Fintype.card V ≤ S.card+∑ v∈S,G.degree v

def SubTotalWitness (S : Finset V) : Prop :=
  Fintype.card V ≤ ∑ v∈S,G.degree v

noncomputable def slaterNumber : ℕ :=
  sInf {n | ∃ S : Finset V, S.card=n ∧ SlaterWitness G S}

noncomputable def subTotalNumber : ℕ :=
  sInf {n | ∃ S : Finset V, S.card=n ∧ SubTotalWitness G S}

def Defined : Prop := SubTotalWitness G univ

omit [DecidableEq V] in
private theorem slater_attained : ∃ S : Finset V, S.card=slaterNumber G ∧ SlaterWitness G S := by
  apply Nat.sInf_mem (s:={n | ∃ S : Finset V, S.card=n ∧ SlaterWitness G S})
  exact ⟨_,univ,rfl,by simp [SlaterWitness]⟩

omit [DecidableEq V] in
private theorem sub_attained (h : Defined G) :
    ∃ S : Finset V, S.card=subTotalNumber G ∧ SubTotalWitness G S := by
  apply Nat.sInf_mem (s:={n | ∃ S : Finset V, S.card=n ∧ SubTotalWitness G S})
  exact ⟨_,univ,rfl,h⟩

omit [DecidableEq V] in
theorem slater_le_subtotal (h : Defined G) : slaterNumber G ≤ subTotalNumber G := by
  obtain ⟨T,ht,hT⟩ := sub_attained G h
  have hw : SlaterWitness G T := by
    unfold SlaterWitness
    unfold SubTotalWitness at hT
    omega
  exact ht ▸ Nat.sInf_le (s:={n | ∃ S : Finset V,S.card=n ∧ SlaterWitness G S}) ⟨T,rfl,hw⟩

/-- At most one extra positive-degree vertex pays for each vertex of a Slater
witness; if fewer remain, all positive degree mass is already enough. -/
theorem subtotal_witness_from_slater (Gdef : Defined G) {S : Finset V}
    (hs : SlaterWitness G S) :
    ∃ T : Finset V, S⊆T ∧ SubTotalWitness G T ∧ T.card≤2*S.card := by
  let B := ((univ : Finset V) \ S).filter (fun v => 0<G.degree v)
  have bd : Disjoint S B := by
    apply Finset.disjoint_left.mpr
    intro v h1 h2
    exact (mem_sdiff.mp (mem_filter.mp h2).1).2 h1
  have hp (v : V) (hv : v∈B) : 1≤G.degree v := (mem_filter.mp hv).2
  have key (A : Finset V) (ha : A⊆B) :
      Disjoint S A := bd.mono_right ha
  by_cases enough : S.card ≤ B.card
  · obtain ⟨A,hA,hAc⟩ := exists_subset_card_eq enough
    have dd := key A hA
    have hsum : S.card ≤ ∑ v∈A,G.degree v := by
      rw [← hAc]
      simpa only [sum_const_nat,Nat.mul_one] using sum_le_sum (fun v hv => hp v (hA hv))
    refine ⟨S∪A,subset_union_left,?_,?_⟩
    · unfold SubTotalWitness SlaterWitness at *
      rw [sum_union dd]
      omega
    · rw [card_union_of_disjoint dd,hAc]
      omega
  · refine ⟨S∪B,subset_union_left,?_,?_⟩
    · unfold SubTotalWitness
      have total : Fintype.card V ≤ ∑ v,G.degree v := Gdef
      have eq : (∑ v∈S∪B,G.degree v) = ∑ v,G.degree v := by
        apply sum_subset (subset_univ _)
        intro v _ h
        have hS : v∉S := fun hv => h (mem_union_left _ hv)
        have hB : v∉B := fun hv => h (mem_union_right _ hv)
        by_contra hb
        exact hB (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hS⟩,Nat.pos_of_ne_zero hb⟩)
      exact eq ▸ total
    · rw [card_union_of_disjoint bd]
      omega

/-- Normalized AutoGraphForge row 104 on the whole defined domain. -/
theorem normalized_104 (h : Defined G) : subTotalNumber G ≤ 2*slaterNumber G := by
  obtain ⟨S,hS,hs⟩ := slater_attained G
  obtain ⟨T,_,ht,hT⟩ := subtotal_witness_from_slater G h hs
  have hh : subTotalNumber G≤T.card := Nat.sInf_le
    (s:={n | ∃ S : Finset V,S.card=n ∧ SubTotalWitness G S}) ⟨T,rfl,ht⟩
  exact hh.trans (hS ▸ hT)

omit [DecidableEq V] in
/-- Normalized AutoGraphForge row 24. A singleton has fewer incident
neighbors than the order of the graph. -/
theorem normalized_24 [Nonempty V] (h : Defined G) : 2≤subTotalNumber G := by
  obtain ⟨S,hS,hs⟩ := sub_attained G h
  by_contra! hsmall
  have cases : S.card=0 ∨ S.card=1 := by omega
  rcases cases with he|he
  · have hs' : S=∅ := card_eq_zero.mp he
    subst S
    have hp : 0<Fintype.card V := Fintype.card_pos
    simp [SubTotalWitness] at hs
  · obtain ⟨v,hv⟩ := card_eq_one.mp he
    subst S
    have hn := G.degree_lt_card_verts v
    simp [SubTotalWitness] at hs
    omega

#print axioms normalized_104
#print axioms normalized_24
end SubTotalSlater

namespace SubTotalSlater
open Finset SimpleGraph

/-- The factor 2 is attained already by the two-vertex complete graph. -/
theorem sharp_factor_two :
    ∃ (H : SimpleGraph Bool) (_ : DecidableRel H.Adj),
      Defined H ∧ slaterNumber H=1 ∧ subTotalNumber H=2 := by
  let H : SimpleGraph Bool := ⊤
  let _ : DecidableRel H.Adj := inferInstanceAs (DecidableRel (⊤ : SimpleGraph Bool).Adj)
  have he (v : Bool) : H.degree v=1 := by
    cases v <;> decide +kernel
  have hd : Defined H := by
    simp [Defined,SubTotalWitness,he]
  have hw : SlaterWitness H {false} := by
    simp [SlaterWitness,he]
  have hS : slaterNumber H≤1 := Nat.sInf_le
    (s:={n | ∃ S : Finset Bool,S.card=n ∧ SlaterWitness H S}) ⟨{false},card_singleton _,hw⟩
  have hs2 := normalized_104 H hd
  have hlo := normalized_24 H hd
  exact ⟨H,inferInstance,hd,by omega,by omega⟩

#print axioms sharp_factor_two
end SubTotalSlater
