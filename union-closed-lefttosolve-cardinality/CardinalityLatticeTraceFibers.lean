import CardinalityBooleanTraceFibers

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- The minimal member containing the point has identical intersection
with every missing member, under directional frequency dominance. -/
theorem lattice_trace_stable_block_of_dominance
    (H : Finset (Finset V)) (T : Finset V) (x : V) (xT : x∈T) (top : T∈H)
    (ints : ∀ P∈H,∀ Q∈H,P∩Q∈H)
    (dominance : ∀ y∈T, (∃ P∈H,y∉P) →
      (∀ P∈H,x∈P → y∈P) →
      (H.filter (fun P => y∈P)).card ≤ (H.filter (fun P => x∈P)).card) :
    ∃ D∈H, x∈D ∧
      (∀ P∈H,∀ Q∈H,x∉P → x∉Q → ∀ y∈D, y∈P ↔ y∈Q) := by
  classical
  let K := H.filter (fun P => x∈P)
  obtain ⟨D,dH,desc⟩ := trace_block_intersection_exists H T top ints K (filter_subset _ _)
  have xd : x∈D := (desc x).mpr ⟨xT,fun P p => (mem_filter.mp p).2⟩
  refine ⟨D,dH,xd,?_⟩
  intro P p Q q xp xq y yd
  by_cases mandatory : ∀ A∈H,y∈A
  · exact iff_of_true (mandatory P p) (mandatory Q q)
  · push Not at mandatory
    obtain ⟨yt,found⟩ := (desc y).mp yd
    have imp : ∀ A∈H,x∈A → y∈A := fun A a xa => found A (mem_filter.mpr ⟨a,xa⟩)
    let L := H.filter (fun A => y∈A)
    have sub : K⊆L := by
      intro A a
      obtain ⟨aF,xa⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨aF,imp A aF xa⟩
    have eq : K=L := eq_of_subset_of_card_le sub (dominance y yt mandatory imp)
    have opp (A : Finset V) (a : A∈H) (xa : x∉A) : y∉A := by
      intro ya
      exact xa (mem_filter.mp (show A∈K from eq.symm ▸ (show A∈L from mem_filter.mpr ⟨a,ya⟩))).2
    exact iff_of_false (opp P p xp) (opp Q q xq)

/-- The chosen point need only dominate the frequencies of nonmandatory
points which it implies. The local lattice may have mandatory points. -/
theorem lattice_trace_double_balance_of_dominance
    (H : Finset (Finset V)) (T : Finset V) (x : V) (xT : x∈T) (top : T∈H)
    (un : ∀ P∈H,∀ Q∈H,P∪Q∈H) (ints : ∀ P∈H,∀ Q∈H,P∩Q∈H)
    (dominance : ∀ y∈T, (∃ P∈H,y∉P) →
      (∀ P∈H,x∈P → y∈P) →
      (H.filter (fun P => y∈P)).card ≤ (H.filter (fun P => x∈P)).card) :
    0≤score H x ∧ 0≤ordinaryBalance H x := by
  obtain ⟨D,dH,xd,stable⟩ := lattice_trace_stable_block_of_dominance H T x xT top ints dominance
  exact trace_stable_block_double_balance H x D xd dH un stable

/-- If a single anchor point is locally maximal in every intersection-
closed fiber (ignoring mandatory competitors), it is a global witness.
Both the fiber lattice and its mandatory points may change. -/
theorem cardinalityWeighted_lattice_trace_fibers
    (F : Finset (Finset V)) (T : Finset V) (x : V) (xT : x∈T) (tF : T∈F)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F)
    (locInter : ∀ R∈F.image (fun A => A\T),
      let H := pointTraceFamily F T R
      ∀ P∈H,∀ Q∈H,P∩Q∈H)
    (locMax : ∀ R∈F.image (fun A => A\T),
      let H := pointTraceFamily F T R
      ∀ y∈T,(∃ P∈H,y∉P) →
        (∀ P∈H,x∈P → y∈P) →
        (H.filter (fun P => y∈P)).card ≤ (H.filter (fun P => x∈P)).card) :
    0≤score F x := by
  apply score_nonnegative_from_pointTrace_fibers F T x xT
  intro R r
  exact lattice_trace_double_balance_of_dominance (pointTraceFamily F T R) T x xT
    (anchor_mem_pointTraceFamily F T R tF cl r) (pointTraceFamily_closed F T R cl)
    (locInter R r) (locMax R r)

#print axioms lattice_trace_stable_block_of_dominance
#print axioms lattice_trace_double_balance_of_dominance
#print axioms cardinalityWeighted_lattice_trace_fibers
end UnionClosedBoundary
