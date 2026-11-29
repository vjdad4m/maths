import FifthEnvelopes

namespace UnionClosedWeights
open Finset
variable {V : Type*} [DecidableEq V]

/-- Padding a profile with zero reciprocal weights does not change any
elementary symmetric sum. -/
theorem es_pad_zero (s t : Finset V) (sub : t ⊆ s) (x : V → ℝ) (d : ℕ) :
    es s (fun i => if i ∈ t then x i else 0) d = es t x d := by
  classical
  have filter_eq : (s.powersetCard d).filter (fun P => P ⊆ t) = t.powersetCard d := by
    ext P
    simp only [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨_,h⟩,ht⟩
      exact ⟨ht,h⟩
    · rintro ⟨ht,h⟩
      exact ⟨⟨ht.trans sub,h⟩,ht⟩
  unfold es
  calc
    _ = ∑ P ∈ (s.powersetCard d).filter (fun P => P ⊆ t),
          ∏ i ∈ P, if i ∈ t then x i else 0 := by
      symm
      apply sum_filter_of_ne
      intro P _ hp
      by_contra h
      rw [not_subset] at h
      obtain ⟨j,hj,hjt⟩ := h
      exact hp (prod_eq_zero hj (if_neg hjt))
    _ = _ := by
      rw [filter_eq]
      apply sum_congr rfl
      intro P hP
      exact prod_congr rfl fun i hi => if_pos ((mem_powersetCard.mp hP).1 hi)

private theorem swap_mass_iff (s : Finset V) (x : V → ℝ) (a : ℝ)
    (hx : ∀ i ∈ s, 0 < x i) :
    (3 * (∑ P ∈ s.powersetCard 3, ∏ i ∈ s \ P, x i) ≤
      ∑ Q ∈ s.powersetCard 4, a * ∏ i ∈ s \ Q, x i) ↔
    3 * es s (fun i => (x i)⁻¹) 3 ≤ a * es s (fun i => (x i)⁻¹) 4 := by
  have pos : 0 < ∏ i ∈ s, x i := prod_pos hx
  rw [← mul_sum,complement_mass_eq s x 3 hx,complement_mass_eq s x 4 hx]
  constructor
  · intro h
    apply le_of_mul_le_mul_right _ pos
    nlinarith only [h]
  · intro h
    have p := mul_le_mul_of_nonneg_right h pos.le
    nlinarith only [p]

/-- A successful subprofile certifies a larger replacement set, even
when the additional positive weights are arbitrarily large. The tested
subprofile may itself be a coordinatewise upper bound. -/
theorem product_three_four_subprofile (s t : Finset V) (sub : t ⊆ s)
    (x y : V → ℝ) (a : ℝ) (ha : 0 ≤ a) (hc : 3 ≤ t.card)
    (hx : ∀ i ∈ s, 0 < x i) (xy : ∀ i ∈ t, x i ≤ y i)
    (h :
      3 * (∑ P ∈ t.powersetCard 3, ∏ i ∈ t \ P, y i) ≤
        ∑ Q ∈ t.powersetCard 4, a * ∏ i ∈ t \ Q, y i) :
    3 * (∑ P ∈ s.powersetCard 3, ∏ i ∈ s \ P, x i) ≤
      ∑ Q ∈ s.powersetCard 4, a * ∏ i ∈ s \ Q, x i := by
  classical
  let u := fun i => (y i)⁻¹
  let v := fun i => (x i)⁻¹
  let p := fun i => if i ∈ t then u i else 0
  have hy : ∀ i ∈ t, 0 < y i := fun i hi => (hx i (sub hi)).trans_le (xy i hi)
  have nu : ∀ i ∈ t, 0 < u i := fun i hi => inv_pos.mpr (hy i hi)
  have nv : ∀ i ∈ s, 0 < v i := fun i hi => inv_pos.mpr (hx i hi)
  have hn : ∀ i ∈ s, 0 ≤ p i := by
    intro i _
    by_cases hi : i ∈ t
    · simpa [p,hi] using (nu i hi).le
    · simp [p,hi]
  have hpv : ∀ i ∈ s, p i ≤ v i := by
    intro i hi
    by_cases h : i ∈ t
    · simpa [p,h,u,v] using (inv_anti₀ (hx i hi) (xy i h))
    · simpa [p,h] using (nv i hi).le
  have eq (d : ℕ) : es s p d = es t u d := es_pad_zero s t sub u d
  have den : 0 < es s p 3 := by rw [eq]; exact es_pos_of_card t u 3 nu hc
  have rate := es_ratio_mono s p v hn hpv 2 den
  have h₀ : 3 * es s p 3 ≤ a * es s p 4 := by
    rw [eq,eq]
    exact (swap_mass_iff t y a hy).mp h
  have h₁ := mul_le_mul_of_nonneg_right h₀ (es_nonneg s v (fun i hi => (nv i hi).le) 3)
  have h₂ := mul_le_mul_of_nonneg_left rate ha
  have hp : (3 * es s v 3) * es s p 3 ≤ (a * es s v 4) * es s p 3 := by
    nlinarith only [h₁,h₂]
  exact (swap_mass_iff s x a hx).mpr (le_of_mul_le_mul_right hp den)

#print axioms es_pad_zero
#print axioms product_three_four_subprofile
end UnionClosedWeights

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- For a unit prerequisite, 13 replacements of at most unit weight and
one at most 4/11 suffice; all other positive weights are unrestricted. -/
theorem thirteen_and_four_elevenths (s t : Finset V) (r : V)
    (hr : r ∉ t) (sub : insert r t ⊆ s) (hc : t.card = 13)
    (x : V → ℝ) (hx : ∀ i ∈ s, 0 < x i)
    (small : x r ≤ 4/11) (light : ∀ i ∈ t, x i ≤ 1) :
    3 * (∑ P ∈ s.powersetCard 3, ∏ i ∈ s \ P, x i) ≤
      ∑ Q ∈ s.powersetCard 4, ∏ i ∈ s \ Q, x i := by
  classical
  suffices h : 3 * (∑ P ∈ s.powersetCard 3, ∏ i ∈ s \ P, x i) ≤
      ∑ Q ∈ s.powersetCard 4, (1 : ℝ) * ∏ i ∈ s \ Q, x i by
    simpa only [one_mul] using h
  have enough : 3 ≤ (insert r t).card := by
    rw [card_insert_of_not_mem hr,hc]
    decide
  apply UnionClosedWeights.product_three_four_subprofile s (insert r t) sub x
    (fun i => if i = r then (4/11 : ℝ) else 1) 1 (by norm_num) enough hx
  · intro i hi
    by_cases h : i = r
    · subst i
      simpa using small
    · have ht : i ∈ t := (mem_insert.mp hi).resolve_left h
      simpa [h] using light i ht
  · simp only [one_mul]
    rw [one_exception_mass t r hr (4/11) 2,one_exception_mass t r hr (4/11) 3,hc]
    norm_num [Nat.choose]

#print axioms thirteen_and_four_elevenths
/-- For a unit prerequisite, 12 replacements of at most unit weight and
one at most 2/15 suffice; all other positive weights are unrestricted. -/
theorem twelve_and_two_fifteenths (s t : Finset V) (r : V)
    (hr : r ∉ t) (sub : insert r t ⊆ s) (hc : t.card = 12)
    (x : V → ℝ) (hx : ∀ i ∈ s, 0 < x i)
    (small : x r ≤ 2/15) (light : ∀ i ∈ t, x i ≤ 1) :
    3 * (∑ P ∈ s.powersetCard 3, ∏ i ∈ s \ P, x i) ≤
      ∑ Q ∈ s.powersetCard 4, ∏ i ∈ s \ Q, x i := by
  classical
  suffices h : 3 * (∑ P ∈ s.powersetCard 3, ∏ i ∈ s \ P, x i) ≤
      ∑ Q ∈ s.powersetCard 4, (1 : ℝ) * ∏ i ∈ s \ Q, x i by
    simpa only [one_mul] using h
  have enough : 3 ≤ (insert r t).card := by
    rw [card_insert_of_not_mem hr,hc]
    decide
  apply UnionClosedWeights.product_three_four_subprofile s (insert r t) sub x
    (fun i => if i = r then (2/15 : ℝ) else 1) 1 (by norm_num) enough hx
  · intro i hi
    by_cases h : i = r
    · subst i
      simpa using small
    · have ht : i ∈ t := (mem_insert.mp hi).resolve_left h
      simpa [h] using light i ht
  · simp only [one_mul]
    rw [one_exception_mass t r hr (2/15) 2,one_exception_mass t r hr (2/15) 3,hc]
    norm_num [Nat.choose]

#print axioms twelve_and_two_fifteenths
/-- The exact nested-sum fifth-degree criterion needs only one successful
upper envelope on a subset of the replacement coordinates. -/
theorem phan_fifth_positive_subprofile [Fintype V] [Nonempty V]
    (F : Finset (Finset V)) (top : (univ : Finset V) ∈ F)
    (cl : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (m : ℕ) (degree : m + 5 = Fintype.card V)
    (x : V → ℝ) (nx : ∀ i, 0 ≤ x i)
    (light : (∃ k l : V, k ≠ l ∧ IsCore (F.image compl) k {k,l} ∧
        IsCore (F.image compl) l {l}) →
      ∃ k l : V, k ≠ l ∧ IsCore (F.image compl) k {k,l} ∧ IsCore (F.image compl) l {l} ∧
        let R := ((univ : Finset V).erase k).erase l
        (∀ i ∈ R, 0 < x i) ∧
        ∃ (T : Finset V) (y : V → ℝ), T ⊆ R ∧ 3 ≤ T.card ∧ (∀ i ∈ T, x i ≤ y i) ∧
          (3 * (∑ P ∈ T.powersetCard 3, ∏ i ∈ T \ P, y i) ≤
            ∑ Q ∈ T.powersetCard 4, x l * ∏ i ∈ T \ Q, y i)) :
    ∃ k : V,
      (∑ A ∈ F.filter (fun A => k ∉ A), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i := by
  classical
  apply phan_fifth_positive_envelope F top cl m degree x nx
  intro h
  obtain ⟨k,l,ne,hk,hl,pos,T,y,sub,card,xy,mass⟩ := light h
  exact ⟨k,l,ne,hk,hl,x,fun i hi => ⟨pos i hi,le_rfl⟩,
    UnionClosedWeights.product_three_four_subprofile _ T sub x y (x l) (nx l) card pos xy mass⟩

#print axioms phan_fifth_positive_subprofile
end UnionClosedBoundary
