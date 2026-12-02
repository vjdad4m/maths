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

/-- Complete a degree-threshold witness by adding positive degree vertices. -/
theorem fill_degree_deficit (Gdef : Defined G) {S : Finset V} (k : ℕ)
    (hs : Fintype.card V ≤ (∑ v∈S,G.degree v)+k) :
    ∃ T : Finset V, S⊆T ∧ SubTotalWitness G T ∧ T.card≤S.card+k := by
  let B := ((univ : Finset V) \ S).filter (fun v => 0<G.degree v)
  have bd : Disjoint S B := by
    apply Finset.disjoint_left.mpr
    intro v h1 h2
    exact (mem_sdiff.mp (mem_filter.mp h2).1).2 h1
  have hp (v : V) (hv : v∈B) : 1≤G.degree v := (mem_filter.mp hv).2
  have key (A : Finset V) (ha : A⊆B) :
      Disjoint S A := bd.mono_right ha
  by_cases enough : k ≤ B.card
  · obtain ⟨A,hA,hAc⟩ := exists_subset_card_eq enough
    have dd := key A hA
    have hsum : k ≤ ∑ v∈A,G.degree v := by
      rw [← hAc]
      simpa only [sum_const_nat,Nat.mul_one] using sum_le_sum (fun v hv => hp v (hA hv))
    refine ⟨S∪A,subset_union_left,?_,?_⟩
    · unfold SubTotalWitness
      rw [sum_union dd]
      omega
    · rw [card_union_of_disjoint dd,hAc]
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

/-- A Slater witness of size s is missing at most s units of degree sum. -/
theorem subtotal_witness_from_slater (Gdef : Defined G) {S : Finset V}
    (hs : SlaterWitness G S) :
    ∃ T : Finset V, S⊆T ∧ SubTotalWitness G T ∧ T.card≤2*S.card := by
  obtain ⟨T,sub,valid,card⟩ := fill_degree_deficit G Gdef (S:=S) S.card (by
    unfold SlaterWitness at hs
    omega)
  exact ⟨T,sub,valid,by omega⟩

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

namespace SubTotalSlater
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def Roman (f : V→ℕ) : Prop :=
  (∀ v, f v≤2) ∧ ∀ v, f v=0 → ∃ w, G.Adj w v ∧ f w=2

noncomputable def romanNumber : ℕ :=
  sInf {n | ∃ f : V→ℕ,(∑v,f v)=n ∧ Roman G f}

omit [DecidableEq V] in
private theorem indicator_sum (p : V→Prop) [DecidablePred p] (m : ℕ) :
    (∑ v,if p v then m else 0) = (univ.filter p).card*m := by
  rw [← sum_filter]
  simp only [sum_const_nat]

/-- Every Roman labeling admits a sub-total degree witness of at most the
same weight, on the full defined domain. -/
theorem subtotal_witness_from_roman (hd : Defined G) {f : V→ℕ} (hf : Roman G f) :
    ∃ T : Finset V, SubTotalWitness G T ∧ T.card≤∑v,f v := by
  let Z := (univ : Finset V).filter (fun v => f v=0)
  let A := (univ : Finset V).filter (fun v => f v=1)
  let S := (univ : Finset V).filter (fun v => f v=2)
  have hz : Z.card ≤ ∑ v∈S,G.degree v := by
    have sub : Z⊆S.biUnion (fun v => G.neighborFinset v) := by
      intro v hv
      obtain ⟨u,adj,hu⟩ := hf.2 v (mem_filter.mp hv).2
      exact mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩,(G.mem_neighborFinset u v).mpr adj⟩
    exact (card_le_card sub).trans
      (by simpa only [card_neighborFinset_eq_degree] using (card_biUnion_le (s:=S) (t:=fun v => G.neighborFinset v)))
  have count : Fintype.card V=Z.card+A.card+S.card := by
    have h (v : V) : (1:ℕ) =
        (if f v=0 then 1 else 0)+(if f v=1 then 1 else 0)+(if f v=2 then 1 else 0) := by
      have hh := hf.1 v
      split <;> split <;> split <;> omega
    calc
      _ = ∑ _v : V,(1:ℕ) := by simp
      _ = ∑ v : V,((if f v=0 then 1 else 0)+(if f v=1 then 1 else 0)+(if f v=2 then 1 else 0)) :=
        sum_congr rfl fun v _ => h v
      _ = _ := by
        rw [sum_add_distrib,sum_add_distrib,indicator_sum,indicator_sum,indicator_sum]
        simp [Z,A,S]
  have wt : (∑ v,f v)=S.card*2+A.card := by
    have hh (v : V) : f v=(if f v=2 then 2 else 0)+(if f v=1 then 1 else 0) := by
      have hd := hf.1 v
      split <;> split <;> omega
    rw [sum_congr rfl (fun v _ => hh v),sum_add_distrib,indicator_sum,indicator_sum]
    simp [S,A]
  have need : Fintype.card V ≤ (∑ v∈S,G.degree v)+(S.card+A.card) := by omega
  obtain ⟨T,_,ht,hT⟩ := fill_degree_deficit G hd _ need
  exact ⟨T,ht,by omega⟩

/-- Exact normalized AutoGraphForge row 101. -/
theorem normalized_101 (hd : Defined G) : subTotalNumber G≤romanNumber G := by
  let A : Set ℕ := {n | ∃ f : V→ℕ,(∑v,f v)=n ∧ Roman G f}
  have hw : (∑ _v : V,(1:ℕ))∈A := by
    refine ⟨fun _ => 1,rfl,?_⟩
    exact ⟨fun _ => (show (1:ℕ)≤2 by decide),fun _ h => by change (1:ℕ)=0 at h; omega⟩
  obtain ⟨f,hf,hR⟩ := Nat.sInf_mem (s:=A) ⟨_,hw⟩
  change (∑ v,f v)=romanNumber G at hf
  obtain ⟨T,hT,hcount⟩ := subtotal_witness_from_roman G hd hR
  have hh : subTotalNumber G≤T.card := Nat.sInf_le
    (s:={n | ∃ T : Finset V,T.card=n ∧ SubTotalWitness G T}) ⟨T,rfl,hT⟩
  exact hh.trans (hf ▸ hcount)

#print axioms subtotal_witness_from_roman
#print axioms normalized_101
end SubTotalSlater
