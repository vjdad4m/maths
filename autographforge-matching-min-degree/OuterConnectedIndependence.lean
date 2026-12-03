import MatchingTotal
import RainbowExtension
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace MaximumMatchingAugment.OuterConnectedIndependence
open SimpleGraph Finset MatchingTotal
open scoped Sym2
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1300000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem dominates_card_bound (cap : ∀ a,G.degree a≤3)
    {D : Finset V} (dom : Dominates G D) : (Dᶜ : Finset V).card≤3*D.card := by
  classical
  have B : (Dᶜ : Finset V)⊆D.biUnion (fun x=>G.neighborFinset x) := by
    intro x h
    obtain ⟨d,dd,e⟩ := (dom x).resolve_left (mem_compl.mp h)
    exact mem_biUnion.mpr ⟨d,dd,(G.mem_neighborFinset _ _).mpr e.symm⟩
  have c := card_le_card B
  have k := card_biUnion_le (s:=D) (t:=fun x=>G.neighborFinset x)
  have bd : (∑ d∈D,(G.neighborFinset d).card)≤∑ _d∈D,(3:ℕ) := by
    exact sum_le_sum (fun a _=>by rw [card_neighborFinset_eq_degree]; exact cap a)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at bd
  omega

private theorem indep_outside_bound (cap : ∀ a,G.degree a≤3)
    {D I : Finset V} (dom : Dominates G D) (ind : G.IsIndepSet I) :
    (I\D).card≤3*(D\I).card := by
  classical
  have B : I\D⊆(D\I).biUnion (fun x=>G.neighborFinset x) := by
    intro x h
    obtain ⟨xI,xD⟩ := mem_sdiff.mp h
    obtain ⟨d,dd,e⟩ := (dom x).resolve_left xD
    have dn : d∉I := fun di=>ind xI di e.ne e
    exact mem_biUnion.mpr ⟨d,mem_sdiff.mpr ⟨dd,dn⟩,(G.mem_neighborFinset _ _).mpr e.symm⟩
  have c := card_le_card B
  have k := card_biUnion_le (s:=D\I) (t:=fun x=>G.neighborFinset x)
  have bd : (∑ d∈D\I,(G.neighborFinset d).card)≤∑ _d∈D\I,(3:ℕ) := by
    exact sum_le_sum (fun a _=>by rw [card_neighborFinset_eq_degree]; exact cap a)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at bd
  omega

private theorem complement_degree_bound (cap : ∀ a,G.degree a≤3)
    {D : Finset V} (dom : Dominates G D) (v : (Dᶜ : Finset V)) :
    (G.induce ((Dᶜ : Finset V) : Set V)).degree v≤2 := by
  classical
  let J := G.induce ((Dᶜ : Finset V) : Set V)
  obtain ⟨a,ma,e⟩ := (dom v.val).resolve_left (mem_compl.mp v.prop)
  let E : (Dᶜ : Finset V) ↪ V := ⟨Subtype.val,fun _ _ h=>Subtype.ext h⟩
  have sub : (J.neighborFinset v).map E⊆(G.neighborFinset v.val).erase a := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hx
    exact mem_erase.mpr
      ⟨fun eq=>by change b.val=a at eq; exact (mem_compl.mp b.prop) (eq.symm ▸ ma),
      (G.mem_neighborFinset _ _).mpr ((J.mem_neighborFinset _ _).mp hb)⟩
  have bound := card_le_card sub
  rw [card_map,card_neighborFinset_eq_degree,card_erase_of_mem
    ((G.mem_neighborFinset _ _).mpr e),card_neighborFinset_eq_degree] at bound
  have c := cap v.val
  change J.degree v≤2
  omega

private theorem complement_edge_budget (cap : ∀ a,G.degree a≤3)
    {D I : Finset V} (dom : Dominates G D) (ind : G.IsIndepSet I)
    (co : (G.induce ((Dᶜ : Finset V) : Set V)).Connected) :
    (Dᶜ : Finset V).card≤2*((Dᶜ : Finset V)\I).card+1 := by
  classical
  let R : Finset V := Dᶜ
  let J := G.induce (R : Set V)
  let X : Finset R := univ.filter (fun x=>x.val∉I)
  let f : R ↪ V := ⟨Subtype.val,fun _ _ h=>Subtype.ext h⟩
  have Xsub : X.map f⊆R\I := by
    intro v h
    obtain ⟨x,hx,rfl⟩ := mem_map.mp h
    exact mem_sdiff.mpr ⟨x.prop,(mem_filter.mp hx).2⟩
  have Xcap := card_le_card Xsub
  rw [card_map] at Xcap
  have sub : J.edgeFinset⊆X.biUnion (fun v=>J.incidenceFinset v) := by
    intro q hq
    induction q using Sym2.inductionOn with
    | _ a b =>
      have e : J.Adj a b := J.mem_edgeFinset.mp hq
      have ne : a.val≠b.val := fun eq=>e.ne (Subtype.ext eq)
      by_cases ai : a.val∈I
      · have bi : b.val∉I := fun h=>ind ai h ne e
        refine mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,bi⟩,?_⟩
        rw [incidenceFinset_eq_filter]
        exact mem_filter.mpr ⟨hq,by simp⟩
      · refine mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ai⟩,?_⟩
        rw [incidenceFinset_eq_filter]
        exact mem_filter.mpr ⟨hq,by simp⟩
  have ecap : J.edgeFinset.card≤2*X.card := by
    calc
      _ ≤ (X.biUnion (fun v=>J.incidenceFinset v)).card := card_le_card sub
      _ ≤ ∑ x∈X,(J.incidenceFinset x).card := card_biUnion_le
      _ ≤ ∑ _x∈X,(2:ℕ) := sum_le_sum fun x _=>by
        rw [J.card_incidenceFinset_eq_degree]
        exact complement_degree_bound G cap dom x
      _ = 2*X.card := by simp [Nat.mul_comm]
  have low : Nat.card (↥R)≤Nat.card J.edgeSet+1 := co.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card (α:=↥R),Fintype.card_coe,
    Nat.card_eq_fintype_card (α:=J.edgeSet),←edgeFinset_card] at low
  change R.card≤2*(R\I).card+1
  omega

/-- Connectivity of the complement and degree at most three force the
independence number to be at most twice the size of the dominating set. -/
theorem subcubic_bound (cap : ∀ a,G.degree a≤3) {D : Finset V}
    (dom : Dominates G D) (co : (G.induce ((Dᶜ : Finset V) : Set V)).Connected) :
    G.indepNum≤2*D.card := by
  classical
  obtain ⟨I,hi⟩ := G.exists_isNIndepSet_indepNum
  have J := indep_outside_bound G cap dom hi.isIndepSet
  have R := dominates_card_bound G cap dom
  have X := complement_edge_budget G cap dom hi.isIndepSet co
  have part := card_sdiff_add_card_inter (Dᶜ : Finset V) I
  have Q : (Dᶜ∩I : Finset V)=I\D := by ext v; simp [and_comm]
  rw [Q] at part
  have dpart := card_sdiff_add_card_inter D I
  have ipart := card_sdiff_add_card_inter I D
  rw [inter_comm I D,hi.card_eq] at ipart
  omega

#print axioms subcubic_bound
end MaximumMatchingAugment.OuterConnectedIndependence
