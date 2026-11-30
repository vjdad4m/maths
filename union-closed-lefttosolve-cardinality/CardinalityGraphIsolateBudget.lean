import CardinalityGraphDerivedFamilies
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace UnionClosedBoundary
open Finset
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- The Boolean interval between B and T has 2^(|T|-|B|) elements. -/
theorem card_of_powerset_interval (B T : Finset W) (sub : B⊆T) :
    (T.powerset.filter (B⊆·)).card=2^(T.card-B.card) := by
  classical
  let U := (T\B).powerset
  have e : T.powerset.filter (B⊆·)=U.image (fun A => B∪A) := by
    ext A
    constructor
    · intro a
      obtain ⟨aT,bA⟩ := mem_filter.mp a
      refine mem_image.mpr ⟨A\B,mem_powerset.mpr (fun x h => mem_sdiff.mpr ⟨mem_powerset.mp aT (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩),?_⟩
      rw [union_comm,sdiff_union_of_subset bA]
    · rintro h
      obtain ⟨C,c,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset sub ((mem_powerset.mp c).trans sdiff_subset)),
        subset_union_left⟩
  have j : Set.InjOn (fun A : Finset W => B∪A) (↑U : Set (Finset W)) := by
    intro A a C c eq
    have recover (H : Finset W) (hm : H∈U) : (B∪H)\B=H := by
      have s : H⊆T\B := mem_powerset.mp hm
      ext x
      have dis : x∈H→x∉B := fun h => (mem_sdiff.mp (s h)).2
      simp only [mem_sdiff,mem_union]
      exact ⟨fun ⟨b,n⟩ => b.resolve_left n,fun h => ⟨Or.inr h,dis h⟩⟩
    change B∪A=B∪C at eq
    rw [←recover A a,←recover C c,eq]
  rw [e,card_image_of_injOn j,card_powerset,card_sdiff_of_subset sub]

noncomputable def graphLocalNeighbors (E : Finset V) (ends : V→Finset W) (T : Finset W) (x : W) :
    Finset W := by
  classical
  exact T.filter (graphAdjacent E ends x)

omit [DecidableEq V] in
private theorem graph_isolate_event_card (E : Finset V) (ends : V→Finset W) (T : Finset W)
    (x : W) (xt : x∈T) :
    (T.powerset.filter (fun S => x∈S ∧ Disjoint S (graphLocalNeighbors E ends T x))).card =
      2^(T.card-(graphLocalNeighbors E ends T x).card-1) := by
  classical
  let N := graphLocalNeighbors E ends T x
  have nx : x∉N := fun h => (mem_filter.mp h).2.1 rfl
  have nT : N⊆T := filter_subset _ _
  have h : {x}⊆T\N := singleton_subset_iff.mpr (mem_sdiff.mpr ⟨xt,nx⟩)
  have eq : T.powerset.filter (fun S => x∈S ∧ Disjoint S N)=
      (T\N).powerset.filter ({x}⊆·) := by
    ext S
    simp only [mem_filter,mem_powerset,singleton_subset_iff]
    constructor
    · rintro ⟨t,s,d⟩
      exact ⟨fun y hy => mem_sdiff.mpr ⟨t hy,fun z => disjoint_left.mp d hy z⟩,s⟩
    · rintro ⟨t,s⟩
      exact ⟨t.trans sdiff_subset,s,disjoint_left.mpr (fun y hy ny => (mem_sdiff.mp (t hy)).2 ny)⟩
  rw [eq,card_of_powerset_interval _ _ h,card_sdiff_of_subset nT,card_singleton]

noncomputable def graphBadSelections (E : Finset V) (ends : V→Finset W) (T : Finset W) :
    Finset (Finset W) := by
  classical
  exact T.powerset.filter (fun S => ¬graphNoIsolates E ends S)

omit [DecidableEq V] in
theorem graph_bad_selections_card_le (E : Finset V) (ends : V→Finset W) (T : Finset W) :
    (graphBadSelections E ends T).card≤
      ∑ x∈T,2^(T.card-(graphLocalNeighbors E ends T x).card-1) := by
  classical
  let B (x : W) := T.powerset.filter (fun S => x∈S ∧ Disjoint S (graphLocalNeighbors E ends T x))
  have sub : graphBadSelections E ends T⊆T.biUnion B := by
    intro S s
    have h : ¬graphNoIsolates E ends S := (mem_filter.mp s).2
    unfold graphNoIsolates at h
    push Not at h
    obtain ⟨x,xs,h⟩ := h
    have st := mem_powerset.mp (mem_filter.mp s).1
    refine mem_biUnion.mpr ⟨x,st xs,mem_filter.mpr ⟨(mem_filter.mp s).1,xs,?_⟩⟩
    refine disjoint_left.mpr (fun y ys hy => ?_)
    exact h y ys (mem_filter.mp hy).2
  calc
    _ ≤ (T.biUnion B).card := card_le_card sub
    _ ≤ ∑ x∈T,(B x).card := card_biUnion_le
    _ = _ := sum_congr rfl (fun x xt => graph_isolate_event_card E ends T x xt)

omit [DecidableEq V] in
/-- The uniform union bound is at most one quarter of the Boolean cube
when 2^d ≥ 2|T| and every vertex has at least d neighbors. -/
theorem graph_log_degree_isolate_budget (E : Finset V) (ends : V→Finset W) (T : Finset W) (d : ℕ)
    (many : 2*T.card≤2^d) (dT : d+1≤T.card)
    (mindeg : ∀ x∈T,d≤(graphLocalNeighbors E ends T x).card) :
    4*(graphBadSelections E ends T).card≤2^T.card := by
  have small : (∑ x∈T,2^(T.card-(graphLocalNeighbors E ends T x).card-1))≤
      T.card*2^(T.card-d-1) := by
    rw [←Nat.nsmul_eq_mul,←sum_const]
    exact sum_le_sum (fun x xt => Nat.pow_le_pow_right (by decide) (by have := mindeg x xt; omega))
  have c := (graph_bad_selections_card_le E ends T).trans small
  calc
    _ ≤ 4*(T.card*2^(T.card-d-1)) := Nat.mul_le_mul_left _ c
    _ = (2*T.card)*(2^(T.card-d-1)*2) := by ring
    _ ≤ 2^d*(2^(T.card-d-1)*2) := Nat.mul_le_mul_right _ many
    _ = 2^T.card := by
      rw [←pow_succ,←pow_add,show d+(T.card-d-1+1)=T.card by omega]

#print axioms graph_bad_selections_card_le
#print axioms graph_log_degree_isolate_budget
end UnionClosedBoundary
