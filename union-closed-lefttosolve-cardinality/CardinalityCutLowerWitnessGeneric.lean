import CardinalitySmall

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- A counterexample with a settled smaller-cut family must have a coordinate whose score
is nonnegative below any chosen point and strictly negative above it.
This supplies an extra linear constraint in each possible lower-witness
branch. -/
theorem cardinalityWeighted_locate_lower_witness
    (F : Finset (Finset V)) (U : Finset V) (z : V)
    (zU : z∈U) (top : U∈F)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (bad : ∀ x : V, score F x<0)
    (small : ∀ G : Finset (Finset V), (∃ A∈G,A.Nonempty) →
      (∀ A∈G,∀ B∈G,A∪B∈G) → (G.biUnion id).card≤(U.erase z).card →
      ∃ x : V, (∑ A∈G.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈G.filter (fun A => x∈A), A.card) :
    let L := F.filter (fun A => z∉A)
    let H := F.filter (fun A => z∈A)
    ∃ x∈U.erase z, 0≤score L x ∧ score H x<0 := by
  classical
  let L := F.filter (fun A => z∉A)
  let H := F.filter (fun A => z∈A)
  have split (x : V) : score L x+score H x=score F x := by
    simpa only [L,H,score,not_not] using
      (sum_filter_add_sum_filter_not F (fun A => z∉A) (contribution x))
  have non : ∃ A∈L, A.Nonempty := by
    by_contra! e
    have low : (-1:ℤ)≤score L z := by
      by_cases empt : (∅:Finset V)∈L
      · have eq : L={∅} := by
          ext A
          rw [mem_singleton]
          exact ⟨fun a => (e A a),fun a => a.symm ▸ empt⟩
        simp [eq,score,contribution]
      · have eq : L=∅ := eq_empty_iff_forall_notMem.mpr
          (fun A m => empt ((e A m) ▸ m))
        simp [eq,score]
    have topH : U∈H := mem_filter.mpr ⟨top,zU⟩
    have other : 0≤∑ A∈H.erase U, contribution z A := by
      apply sum_nonneg
      intro A a
      have x : z∈A := (mem_filter.mp (mem_erase.mp a).2).2
      simp [contribution,x]
    have hi : (1:ℤ)≤score H z := by
      change 1≤∑ A∈H,contribution z A
      rw [←sum_erase_add _ _ topH]
      rw [show contribution z U=(U.card:ℤ) by simp [contribution,zU]]
      have pos := card_pos.mpr ⟨z,zU⟩
      omega
    have q := split z
    have b := bad z
    omega
  have ls : ∀ A∈L,A⊆U.erase z := by
    intro A a x ax
    obtain ⟨aF,n⟩ := mem_filter.mp a
    exact mem_erase.mpr ⟨fun e => n (e ▸ ax),hsub A aF ax⟩
  have lcap : (L.biUnion id).card≤(U.erase z).card :=
    card_le_card (biUnion_subset.mpr ls)
  have union (A : Finset V) (a : A∈L) (B : Finset V) (b : B∈L) : A∪B∈L := by
    obtain ⟨aF,az⟩ := mem_filter.mp a
    obtain ⟨bF,bz⟩ := mem_filter.mp b
    exact mem_filter.mpr ⟨hu _ aF _ bF,fun w => (mem_union.mp w).elim az bz⟩
  obtain ⟨x,hx⟩ := small L non union lcap
  have low := (score_nonneg_iff L x).mpr hx
  have xU : x∈U.erase z := by
    by_contra! n
    have all (A : Finset V) (a : A∈L) : x∉A := fun ax => n (ls A a ax)
    have f : L.filter (fun A => x∉A)=L := filter_eq_self.mpr all
    have g : L.filter (fun A => x∈A)=∅ := eq_empty_iff_forall_notMem.mpr (fun A a =>
      all A (mem_filter.mp a).1 (mem_filter.mp a).2)
    rw [f,g,sum_empty] at hx
    obtain ⟨A,a,_⟩ := non
    have p : 0<∑ B∈L, (B.card+1) :=
      sum_pos' (fun _ _ => Nat.zero_le _) ⟨A,a,by omega⟩
    omega
  have q := split x
  have b := bad x
  have hi : score H x<0 := by omega
  exact ⟨x,xU,low,hi⟩

#print axioms cardinalityWeighted_locate_lower_witness
end UnionClosedBoundary

