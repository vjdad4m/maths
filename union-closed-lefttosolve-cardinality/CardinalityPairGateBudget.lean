import CardinalityPointTraceDecomposition

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

abbrev singleGateTrace (x y : V) (P : Finset V) : Prop :=
  (x∈P ∧ y∉P) ∨ (y∈P ∧ x∉P)

private def pairTraceWeight (r : ℕ) (x y : V) (P : Finset V) : ℤ :=
  contribution x P+contribution y P+
    (r:ℤ)*((if x∈P then (1:ℤ) else -1)+(if y∈P then (1:ℤ) else -1))

private theorem pair_trace_score_eq
    (H : Finset (Finset V)) (r : ℕ) (x y : V) :
    (score H x+(r:ℤ)*ordinaryBalance H x)+(score H y+(r:ℤ)*ordinaryBalance H y)=
      ∑ P∈H,pairTraceWeight r x y P := by
  classical
  simp only [score,ordinaryBalance,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro P _
  unfold pairTraceWeight
  ring

/-- For an anchor T and two chosen points, full completion pays the
empty trace, and each single-gate trace costs exactly one. A bound on
the number of those traces is enough at arbitrary overlap size. -/
theorem cardinalityWeighted_pair_gate_budget
    (F : Finset (Finset V)) (T : Finset V) (x y : V) (_xy : x≠y)
    (xt : x∈T) (yt : y∈T) (tF : T∈F)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F)
    (hits : ∀ A∈F,(A∩T).Nonempty → x∈A ∨ y∈A)
    (count : ∀ R∈F.image (fun A => A\T),
      ((pointTraceFamily F T R).filter (singleGateTrace x y)).card+2≤2*T.card) :
    ∃ z∈({x,y}:Finset V),0≤score F z := by
  classical
  have eachFiber (R : Finset V) (r : R∈F.image (fun A => A\T)) :
      0≤∑ P∈pointTraceFamily F T R,pairTraceWeight R.card x y P := by
    let H := pointTraceFamily F T R
    let E := H.erase T
    let L := E.filter (singleGateTrace x y)
    have top : T∈H := anchor_mem_pointTraceFamily F T R tF cl r
    have cnt := count R r
    change (H.filter (singleGateTrace x y)).card+2≤2*T.card at cnt
    have leL : L.card≤(H.filter (singleGateTrace x y)).card := by
      apply card_le_card
      intro P p
      exact mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp p).1).2,(mem_filter.mp p).2⟩
    have needed : (L.card:ℤ)+2≤2*(T.card:ℤ) := by omega
    let low (P : Finset V) : ℤ :=
      (if P=∅ then -(2*(R.card:ℤ)+2) else 0)+
      (if singleGateTrace x y P then -1 else 0)
    have lower (P : Finset V) (p : P∈E) : low P≤pairTraceWeight R.card x y P := by
      have memH := (mem_erase.mp p).2
      have guard (pn : P.Nonempty) : x∈P ∨ y∈P := by
        obtain ⟨A,a,eq⟩ := mem_image.mp memH
        obtain ⟨aF,_⟩ := mem_filter.mp a
        rcases hits A aF (eq.symm ▸ pn) with yes|yes
        · exact Or.inl (eq ▸ mem_inter.mpr ⟨yes,xt⟩)
        · exact Or.inr (eq ▸ mem_inter.mpr ⟨yes,yt⟩)
      by_cases px : x∈P
      · have nonempty : P≠∅ := nonempty_iff_ne_empty.mp ⟨x,px⟩
        by_cases py : y∈P
        · simp [low,pairTraceWeight,contribution,singleGateTrace,px,py,nonempty]
          omega
        · simp [low,pairTraceWeight,contribution,singleGateTrace,px,py,nonempty]
          omega
      by_cases py : y∈P
      · have nonempty : P≠∅ := nonempty_iff_ne_empty.mp ⟨y,py⟩
        simp [low,pairTraceWeight,contribution,singleGateTrace,px,py,nonempty]
        omega
      have empty : P=∅ := by
        by_contra! h
        exact (guard h).elim px py
      rw [empty]
      simp [low,pairTraceWeight,contribution]
      omega
    have sumlow : -(2*(R.card:ℤ)+2)-(L.card:ℤ)≤∑ P∈E,low P := by
      have zeros :
          -(2*(R.card:ℤ)+2)≤∑ P∈E,if P=∅ then -(2*(R.card:ℤ)+2) else 0 := by
        rw [sum_ite_eq']
        split <;> omega
      have ones : (∑ P∈E,if singleGateTrace x y P then (-1:ℤ) else 0)=-(L.card:ℤ) := by
        rw [←sum_filter,sum_const,nsmul_eq_mul]
        ring
      unfold low
      rw [sum_add_distrib,ones]
      omega
    have rest := sumlow.trans (sum_le_sum lower)
    have full : pairTraceWeight R.card x y T=2*((R.card:ℤ)+(T.card:ℤ)) := by
      simp [pairTraceWeight,contribution,xt,yt]
      ring
    change 0≤∑ P∈H,pairTraceWeight R.card x y P
    rw [←sum_erase_add H _ top,full]
    change 0≤(∑ P∈E,pairTraceWeight R.card x y P)+2*((R.card:ℤ)+(T.card:ℤ))
    omega
  have both : 0≤score F x+score F y := by
    rw [score_eq_trace_fiber_sum F T x xt,score_eq_trace_fiber_sum F T y yt,←sum_add_distrib]
    apply sum_nonneg
    intro R r
    rw [pair_trace_score_eq]
    exact eachFiber R r
  by_cases hx : 0≤score F x
  · exact ⟨x,by simp,hx⟩
  exact ⟨y,by simp,by omega⟩

#print axioms cardinalityWeighted_pair_gate_budget
end UnionClosedBoundary
