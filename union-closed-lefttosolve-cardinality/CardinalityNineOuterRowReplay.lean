import CardinalityNineOuterRestoredChecker

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask

abbrev OuterRouteRow := ℕ × List (ℕ × (ℕ × MaskRewire 9))

private theorem outerRoute_find_row (R : NineOuterRoutes)
    (distinct : (R.map Prod.fst).Nodup) {r : OuterRouteRow} (hr : r∈R) :
    R.find? (fun z => z.1==r.1)=some r := by
  induction R with
  | nil => cases hr
  | cons z T ih =>
    simp only [List.map_cons,List.nodup_cons] at distinct
    rw [List.find?_cons]
    rcases List.mem_cons.mp hr with e|tail
    · subst r
      simp
    · have ne : z.1≠r.1 := fun e => distinct.1
        (e.symm ▸ List.mem_map.mpr ⟨r,tail,rfl⟩)
      have test : (z.1==r.1)=false := Bool.eq_false_iff.mpr
        (fun eq => ne (beq_iff_eq.mp eq))
      rw [test]
      exact ih distinct.2 tail

theorem outerRoute_check_of_row (s : OmissionShape) (cases : Array (NineOuterCase s))
    (R : NineOuterRoutes) (distinct : (R.map Prod.fst).Nodup)
    {r : OuterRouteRow} (hr : r∈R) {a : ℕ}
    (check : checkOuterRoute s cases [r] r.1 a) :
    checkOuterRoute s cases R r.1 a := by
  have h : outerRouteOf R r.1 a = outerRouteOf [r] r.1 a := by
    unfold outerRouteOf
    rw [outerRoute_find_row R distinct hr]
    simp
  unfold checkOuterRoute at *
  rw [h]
  exact check

theorem outerRoute_reassemble (s : OmissionShape) (cases : Array (NineOuterCase s))
    (R : NineOuterRoutes) (distinct : (R.map Prod.fst).Nodup)
    (routed : ∀ d∈outerSlots s 7, d∈R.map Prod.fst ∨
      ∀ a∈outerSlots s 6, a|||d=d)
    (rows : ∀ r∈R, ∀ a∈outerSlots s 6, a|||r.1≠r.1 →
      checkOuterRoute s cases [r] r.1 a) :
    ∀ d∈outerSlots s 7, ∀ a∈outerSlots s 6, a|||d≠d → checkOuterRoute s cases R d a := by
  intro d dm a am h
  rcases routed d dm with cover|none
  · obtain ⟨r,rR,rd⟩ := List.mem_map.mp cover
    exact rd ▸ outerRoute_check_of_row s cases R distinct rR (rows r rR a am (rd.symm ▸ h))
  · exact (h (none a am)).elim

#print axioms outerRoute_reassemble
end UnionClosedBoundary.FiniteMask
