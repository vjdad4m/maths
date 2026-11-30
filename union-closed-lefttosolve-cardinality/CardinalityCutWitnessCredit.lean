import CardinalityCutWeightedCredit

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Exact weighted deficit demanded at a lower-branch witness. The
penalty term is the mass of the smaller proper members shared by the
cut point and the witness, not just their count. -/
theorem cut_witness_weight_deficit
    (F : Finset (Finset V)) (U : Finset V) {x y : V}
    (hU : U ∈ F) (hx : x ∈ U) (hy : y ∈ U) (hne : x ≠ y)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (below : 0 ≤ score (F.filter (fun A => x ∉ A)) y) (bad : score F y < 0) :
    let H := (F.filter (fun A => x ∈ A)).erase U
    let L := H.filter (fun A => A.card + 1 ≠ U.card)
    let C := H.filter (fun A => A.card + 1 = U.card)
    let e : ℤ := if U.erase y ∈ F then 1 else 0
    (U.card : ℤ) + 1 + ((U.card : ℤ) - 1) * C.card -
      (2*(U.card : ℤ)-1)*e +
      (∑ A ∈ L.filter (fun A => y ∈ A), (2*(A.card : ℤ)+1))
        ≤ ∑ A ∈ L, ((A.card : ℤ)+1) := by
  classical
  let G := F.filter (fun A => x ∈ A)
  let H := G.erase U
  let L := H.filter (fun A => A.card + 1 ≠ U.card)
  let C := H.filter (fun A => A.card + 1 = U.card)
  let Cp := C.filter (fun A => y ∈ A)
  let Cm := C.filter (fun A => y ∉ A)
  let e : ℤ := if U.erase y ∈ F then 1 else 0
  let n : ℤ := U.card
  have topG : U ∈ G := mem_filter.mpr ⟨hU,hx⟩
  have hC (A : Finset V) (aC : A ∈ C) : A ⊆ U ∧ A.card + 1 = U.card := by
    obtain ⟨h, rank⟩ := mem_filter.mp aC
    exact ⟨hsub A (mem_filter.mp (mem_erase.mp h).2).1,rank⟩
  have unique (A : Finset V) (ha : A ∈ Cm) : A = U.erase y := by
    obtain ⟨aC,ny⟩ := mem_filter.mp ha
    obtain ⟨sub,rank⟩ := hC A aC
    refine eq_of_subset_of_card_le (fun z hz => mem_erase.mpr ⟨fun h => ny (h ▸ hz),sub hz⟩) ?_
    rw [card_erase_of_mem hy]
    omega
  have erased (a : U.erase y ∈ F) : U.erase y ∈ Cm := by
    have ne : U.erase y ≠ U := fun h => (notMem_erase y U) (h.symm ▸ hy)
    have power : (U.erase y).card+1=U.card := by
      rw [card_erase_of_mem hy]
      have p := card_pos.mpr ⟨y,hy⟩
      omega
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_erase.mpr ⟨ne,mem_filter.mpr ⟨a,mem_erase.mpr ⟨hne,hx⟩⟩⟩,power⟩,
      notMem_erase y U⟩
  have misses : (Cm.card : ℤ) = e := by
    by_cases q : U.erase y ∈ F
    · have eq : Cm = {U.erase y} := by
        ext A
        simp only [mem_singleton]
        exact ⟨unique A,fun h => h.symm ▸ erased q⟩
      simp [eq,e,q]
    · have eq : Cm = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro A Ams
        have f : A ∈ F :=
          (mem_filter.mp (mem_erase.mp (mem_filter.mp (mem_filter.mp Ams).1).1).2).1
        exact q (unique A Ams ▸ f)
      simp [eq,e,q]
  have cnt : (Cp.card : ℤ) = (C.card : ℤ) - e := by
    have eq : Cp.card + Cm.card = C.card := card_filter_add_card_filter_not (fun A => y ∈ A)
    omega
  have pos : (∑ A ∈ Cp, contribution y A) = (Cp.card : ℤ)*(n-1) := by
    have p (A : Finset V) (a : A ∈ Cp) : contribution y A = n-1 := by
      obtain ⟨aC,ya⟩ := mem_filter.mp a
      have ranks := (hC A aC).2
      simp only [contribution, if_pos ya, n]
      omega
    rw [sum_congr rfl p,sum_const,nsmul_eq_mul]
  have neg : (∑ A ∈ Cm, contribution y A) = (Cm.card : ℤ)*(-n) := by
    have p (A : Finset V) (a : A ∈ Cm) : contribution y A = -n := by
      obtain ⟨aC,ya⟩ := mem_filter.mp a
      have ranks := (hC A aC).2
      simp only [contribution, if_neg ya, n]
      omega
    rw [sum_congr rfl p,sum_const,nsmul_eq_mul]
  have cutL : (∑ A ∈ L, contribution y A) =
      (∑ A ∈ L.filter (fun A => y ∈ A), (2*(A.card : ℤ)+1)) -
      ∑ A ∈ L, ((A.card : ℤ)+1) := by
    conv_rhs => rw [sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro A _
    by_cases m : y ∈ A <;> simp [contribution,m] <;> omega
  have splitC : (∑ A ∈ Cp, contribution y A) + (∑ A ∈ Cm, contribution y A) =
      ∑ A ∈ C, contribution y A := sum_filter_add_sum_filter_not _ _ _
  have splitH : (∑ A ∈ C, contribution y A) + (∑ A ∈ L, contribution y A) =
      ∑ A ∈ H, contribution y A := sum_filter_add_sum_filter_not _ _ _
  have top : contribution y U = n := by simp [contribution,hy,n]
  have exactAbove : score G y =
      n + (n-1)*C.card - (2*n-1)*e +
        (∑ A ∈ L.filter (fun A => y ∈ A), (2*(A.card : ℤ)+1)) -
        ∑ A ∈ L, ((A.card : ℤ)+1) := by
    unfold score
    rw [← sum_erase_add _ _ topG, show G.erase U = H by rfl,
      ← splitH,← splitC,pos,neg,cutL,misses,cnt,top]
    ring
  have partition : score (F.filter (fun A => x ∉ A)) y + score G y = score F y := by
    simpa only [G,score,not_not] using
      (sum_filter_add_sum_filter_not F (fun A => x ∉ A) (contribution y))
  change n+1+(n-1)*C.card-(2*n-1)*e +
    (∑ A ∈ L.filter (fun A => y ∈ A), (2*(A.card : ℤ)+1)) ≤ ∑ A ∈ L, ((A.card : ℤ)+1)
  omega

#print axioms cut_witness_weight_deficit
end UnionClosedBoundary
