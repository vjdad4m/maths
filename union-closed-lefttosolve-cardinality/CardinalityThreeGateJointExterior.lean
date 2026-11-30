import CardinalityThreeGateJointTrace

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem exterior_split_by_traces (F : Finset (Finset V)) (T U : Finset V)
    (dis : Disjoint T U) (covers : ∀ A∈F,A⊆T∪U) :
    (∑ x∈U,score F x)=
      ∑ R∈F.image (fun A => A\T),
        ∑ P∈pointTraceFamily F T R,exteriorRankScore U.card R.card P.card := by
  classical
  unfold score
  rw [sum_comm]
  change (∑ A∈F,memberBlockScore U A)=_
  rw [←sum_fiberwise_of_maps_to
    (fun A (a : A∈F) => mem_image_of_mem (fun B => B\T) a) (memberBlockScore U)]
  apply sum_congr rfl
  intro R _
  unfold pointTraceFamily
  rw [sum_image (trace_inj_on_fiber F T R)]
  change (∑ A∈outsideFiber F T R,memberBlockScore U A)=_
  apply sum_congr rfl
  intro A a
  obtain ⟨aF,ext⟩ := mem_filter.mp a
  have e : A∩U=R := by
    rw [←ext]
    ext x
    constructor
    · intro h
      obtain ⟨xA,xU⟩ := mem_inter.mp h
      exact mem_sdiff.mpr ⟨xA,fun xT => disjoint_left.mp dis xT xU⟩
    · intro h
      obtain ⟨xA,nT⟩ := mem_sdiff.mp h
      exact mem_inter.mpr ⟨xA,(mem_union.mp (covers A aF xA)).resolve_left nT⟩
  have sized : A.card=R.card+(A∩T).card := by
    rw [←ext,card_sdiff_add_card_inter]
  rw [memberBlockScore_formula,e,sized,exteriorRankScore,Nat.cast_add]

/-- For a large anchor attached through three arbitrary points, the
weighted inequality holds even if every anchor point fails. This
covers an exterior up to five times as large as the anchor, regardless
of which fibers are exceptional. -/
theorem cardinalityWeighted_three_gates_joint_exterior
    (F : Finset (Finset V)) (T G U : Finset V)
    (gT : G⊆T) (gc : G.card=3) (dis : Disjoint T U) (tF : T∈F)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F)
    (covers : ∀ A∈F,A⊆T∪U)
    (small : ∀ A∈F,A∩T⊆G ∨ T⊆A)
    (tLarge : 37≤T.card) (ratio : U.card≤5*T.card) :
    ∃ x∈G∪U,0≤score F x := by
  classical
  have combined :
      0≤(3*(U.card:ℤ))*(∑ x∈G,score F x)+(∑ y∈U,score F y) := by
    rw [gate_aggregate_split_by_traces F T G gT,exterior_split_by_traces F T U dis covers,
      mul_sum,←sum_add_distrib]
    apply sum_nonneg
    intro R r
    rw [mul_sum,←sum_add_distrib]
    let H := pointTraceFamily F T R
    change 0≤∑ P∈H,jointTraceScore G U.card R.card P
    have rBound : R.card≤U.card := by
      apply card_le_card
      obtain ⟨A,aF,e⟩ := mem_image.mp r
      rw [←e]
      intro x xA
      obtain ⟨m,n⟩ := mem_sdiff.mp xA
      exact (mem_union.mp (covers A aF m)).resolve_left n
    have cut : ∀ P∈H.erase T,P⊆G := by
      intro P p
      obtain ⟨ne,pH⟩ := mem_erase.mp p
      obtain ⟨A,a,e⟩ := mem_image.mp pH
      obtain ⟨aF,_⟩ := mem_filter.mp a
      exact e ▸ (small A aF).resolve_right (fun h => ne (e.symm.trans (inter_eq_right.mpr h)))
    exact three_gate_joint_trace_budget H T G U.card R.card gT gc
      (anchor_mem_pointTraceFamily F T R tF cl r) tLarge ratio rBound cut
      (pointTraceFamily_closed F T R cl)
  by_contra! no
  have gn : G.Nonempty := card_pos.mp (by omega)
  have gs := sum_neg (fun x xg => no x (mem_union_left U xg)) gn
  by_cases un : U.Nonempty
  · have us := sum_neg (fun x xu => no x (mem_union_right G xu)) un
    have w := Int.mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ)≤3*(U.card:ℤ) by omega)
      (le_of_lt gs)
    omega
  · have zero : U=∅ := by simpa [nonempty_iff_ne_empty] using un
    have sub : ∀ A∈F,(A\T).card+8≤3*T.card := by
      intro A aF
      have s : A⊆T := by simpa [zero] using covers A aF
      rw [sdiff_eq_empty_iff_subset.mpr s,card_empty]
      omega
    obtain ⟨x,xg,h⟩ := cardinalityWeighted_three_gates_short_exterior F T G gT gc tF cl small sub
    exact (not_lt_of_ge h) (no x (mem_union_left U xg))

#print axioms cardinalityWeighted_three_gates_joint_exterior
end UnionClosedBoundary
