import CardinalitySevenComplete

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- If there is no sextic, complements of distinct quintics intersect
in at most one point. Unmarked points occur once, and points whose
deletion is a seven-set occur at most three times. -/
theorem eight_no_six_quintic_budget
    (F : Finset (Finset V)) (U : Finset V) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hno : ∀ A ∈ F, A.card ≠ 6) :
    3 * (F.filter (fun A => A.card = 5)).card ≤
      8 + 2 * (F.filter (fun A => A.card = 7)).card := by
  classical
  let P := F.filter (fun A => A.card = 5)
  let E := F.filter (fun A => A.card = 7)
  let C := P.image (fun A => U \ A)
  let marked := U.filter (fun x => U.erase x ∈ F)
  let cf (x : V) := C.filter (fun X => x ∈ X)
  have Psub (A : Finset V) (ha : A ∈ P) := hsub A (mem_filter.mp ha).1
  have injective (A : Finset V) (ha : A ∈ P) (B : Finset V) (hb : B ∈ P)
      (e : U \ A = U \ B) : A = B := by
    have eq := congrArg (fun X => U \ X) e
    rwa [Finset.sdiff_sdiff_eq_self (Psub A ha),Finset.sdiff_sdiff_eq_self (Psub B hb)] at eq
  have Cp : C.card = P.card := card_image_of_injOn injective
  have cfData (A : Finset V) (ha : A ∈ C) : A ⊆ U ∧ A.card = 3 := by
    obtain ⟨B,hB,rfl⟩ := mem_image.mp ha
    exact ⟨sdiff_subset,by rw [card_sdiff_of_subset (Psub B hB),hU,(mem_filter.mp hB).2]⟩
  have close {A B : Finset V} (ha : A ∈ C) (hb : B ∈ C) (hne : A ≠ B) :
      (A ∩ B).card ≤ 1 ∧ ∀ x ∈ A ∩ B, U.erase x ∈ F := by
    obtain ⟨X,hX,rfl⟩ := mem_image.mp ha
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hb
    obtain ⟨hXF,hX5⟩ := mem_filter.mp hX
    obtain ⟨hYF,hY5⟩ := mem_filter.mp hY
    have hh : X ≠ Y := fun he => hne (congrArg (U \ ·) he)
    have ht : 5 < (X ∪ Y).card := by
      by_contra! hn
      have eX : X = X ∪ Y := eq_of_subset_of_card_le subset_union_left (by omega)
      have eY : Y = X ∪ Y := eq_of_subset_of_card_le subset_union_right (by omega)
      exact hh (eX.trans eY.symm)
    have hXY := hu X hXF Y hYF
    have hn := hno _ hXY
    have e : (U \ X) ∩ (U \ Y) = U \ (X ∪ Y) := by
      ext a
      simp only [mem_inter,mem_sdiff,mem_union,not_or]
      tauto
    have hU' := hsub _ hXY
    have hc : (U \ (X ∪ Y)).card = 8 - (X ∪ Y).card := by rw [card_sdiff_of_subset hU',hU]
    rw [e]
    refine ⟨by omega,?_⟩
    intro a ha
    obtain ⟨haU,hax⟩ := mem_sdiff.mp ha
    have ne : 0 < (U \ (X ∪ Y)).card := card_pos.mpr ⟨a,ha⟩
    have eq : X ∪ Y = U.erase a := by
      apply eq_of_subset_of_card_le
      · intro b hb
        exact mem_erase.mpr ⟨fun t => hax (t ▸ hb),hU' hb⟩
      · rw [card_erase_of_mem haU,hU]
        omega
    rwa [eq] at hXY
  have capMark : marked.card ≤ E.card := by
    have ub := card_le_card_of_injOn (fun x => U.erase x) (s := marked) (t := E)
      (fun x hx => by
        obtain ⟨hxU,hf⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hf,by rw [card_erase_of_mem hxU,hU]⟩)
      (fun x hx y hy eq => by
        by_contra! ne
        have hxU := (mem_filter.mp hx).1
        have hm : x ∈ U.erase y := mem_erase.mpr ⟨ne,hxU⟩
        change U.erase x = U.erase y at eq
        exact (notMem_erase x U) (eq.symm ▸ hm))
    exact ub
  have triplePack (x : V) (hx : x ∈ U) : (cf x).card ≤ 3 := by
    have d : (↑(cf x) : Set (Finset V)).PairwiseDisjoint (fun A => A.erase x) := by
      intro A hA B hB hAB
      obtain ⟨haP,hax⟩ := mem_filter.mp hA
      obtain ⟨hbP,hbx⟩ := mem_filter.mp hB
      apply disjoint_left.mpr
      intro y hy hz
      have hsub : ({x,y} : Finset V) ⊆ A ∩ B := by
        refine insert_subset_iff.mpr ⟨mem_inter.mpr ⟨hax,hbx⟩,?_⟩
        exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hy).2,(mem_erase.mp hz).2⟩)
      have hle := card_le_card hsub
      have cc := (close haP hbP hAB).1
      rw [card_insert_of_notMem (by simpa using (mem_erase.mp hy).1.symm),card_singleton] at hle
      omega
    have hcov : (cf x).biUnion (fun A => A.erase x) ⊆ U.erase x := by
      intro z hz
      obtain ⟨A,hA,hz⟩ := mem_biUnion.mp hz
      exact mem_erase.mpr ⟨(mem_erase.mp hz).1,
        (cfData A (mem_filter.mp hA).1).1 (mem_erase.mp hz).2⟩
    have hle := card_le_card hcov
    rw [card_biUnion d,card_erase_of_mem hx,hU] at hle
    have each (A : Finset V) (hA : A ∈ cf x) : (A.erase x).card = 2 := by
      obtain ⟨hAC,hax⟩ := mem_filter.mp hA
      rw [card_erase_of_mem hax,(cfData A hAC).2]
    rw [sum_congr rfl each,sum_const,nsmul_eq_mul] at hle
    change (cf x).card * 2 ≤ 7 at hle
    omega
  have unmarked (x : V) (hx : x ∈ U) (hn : x ∉ marked) : (cf x).card ≤ 1 := by
    apply card_le_one.mpr
    intro A hA B hB
    by_contra hAB
    obtain ⟨haC,hax⟩ := mem_filter.mp hA
    obtain ⟨hbC,hbx⟩ := mem_filter.mp hB
    exact hn (mem_filter.mpr ⟨hx,(close haC hbC hAB).2 x (mem_inter.mpr ⟨hax,hbx⟩)⟩)
  have total : ∑ x ∈ U, (cf x).card = 3*C.card := by
    calc
      _ = ∑ x ∈ U, ∑ A ∈ C, (if x ∈ A then (1 : ℕ) else 0) := by
        apply sum_congr rfl
        intro x _
        rw [← sum_filter]
        simp only [cf,sum_const,nsmul_eq_mul,mul_one]; rfl
      _ = ∑ A ∈ C, ∑ x ∈ U, (if x ∈ A then (1 : ℕ) else 0) := sum_comm
      _ = _ := by
        have each (A : Finset V) (ha : A ∈ C) :
            ∑ x ∈ U, (if x ∈ A then (1 : ℕ) else 0) = 3 := by
          rw [← sum_filter]
          have eq : U.filter (fun x => x ∈ A) = A := by
            ext x
            exact ⟨fun h => (mem_filter.mp h).2,fun h =>
              mem_filter.mpr ⟨(cfData A ha).1 h,h⟩⟩
          rw [eq,sum_const,nsmul_eq_mul,mul_one,(cfData A ha).2]; rfl
        rw [sum_congr rfl each,sum_const,nsmul_eq_mul,mul_comm]; rfl
  have sumBound : (∑ x ∈ U, (cf x).card) ≤ 8 + 2*marked.card := by
    calc
      _ ≤ ∑ x ∈ U, ((1 : ℕ) + if x ∈ marked then 2 else 0) := by
        apply sum_le_sum
        intro x hx
        by_cases hm : x ∈ marked
        · simpa [hm] using triplePack x hx
        · simpa [hm] using unmarked x hx hm
      _ = _ := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,hU,← sum_filter]
        have hEq : U.filter (fun x => x ∈ marked) = marked := by
          ext x
          exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩⟩
        rw [hEq,sum_const,nsmul_eq_mul,mul_comm]; rfl
  rw [total,Cp] at sumBound
  change 3*P.card ≤ 8+2*E.card
  omega

#print axioms eight_no_six_quintic_budget
end UnionClosedBoundary
