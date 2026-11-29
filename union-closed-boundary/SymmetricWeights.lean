import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace UnionClosedWeights
open Finset
variable {V : Type*} [DecidableEq V]

def es (s : Finset V) (x : V → ℝ) (k : ℕ) : ℝ :=
  ∑ A ∈ s.powersetCard k, ∏ j ∈ A, x j

omit [DecidableEq V] in theorem es_zero (s : Finset V) (x : V → ℝ) : es s x 0 = 1 := by
  simp [es]

omit [DecidableEq V] in theorem es_nonneg (s : Finset V) (x : V → ℝ) (hx : ∀ j ∈ s, 0 ≤ x j) (k : ℕ) :
    0 ≤ es s x k :=
  sum_nonneg fun _ hA => prod_nonneg fun j hj => hx j ((mem_powersetCard.mp hA).1 hj)

theorem es_insert (s : Finset V) (x : V → ℝ) (j : V) (hj : j ∉ s) (k : ℕ) :
    es (insert j s) x (k+1) = es s x (k+1) + x j * es s x k := by
  classical
  unfold es
  rw [powersetCard_succ_insert hj, union_comm]
  have nonmem (A : Finset V) (hA : A ∈ s.powersetCard k) : j ∉ A :=
    fun h => hj ((mem_powersetCard.mp hA).1 h)
  rw [sum_union]
  · rw [sum_image]
    · rw [mul_sum]
      rw [add_comm]
      congr 1
      exact sum_congr rfl fun A ha => prod_insert (nonmem A ha)
    · intro A ha B hb e
      simpa [erase_insert (nonmem A ha), erase_insert (nonmem B hb)] using congrArg (erase · j) e
  · rw [disjoint_left]
    intro A hA hB
    obtain ⟨B,hB',rfl⟩ := mem_image.mp hA
    exact hj ((mem_powersetCard.mp hB).1 (mem_insert_self _ _))

/-- The nonnegative elementary symmetric sums have decreasing consecutive
ratios, expressed without division, including at zero coordinates. -/
theorem es_cross (s : Finset V) (x : V → ℝ) (hx : ∀ j ∈ s, 0 ≤ x j)
    (i j : ℕ) (hij : i ≤ j) :
    es s x i * es s x (j+2) ≤ es s x (i+1) * es s x (j+1) := by
  classical
  induction s using Finset.induction_on generalizing i j with
  | empty =>
    have zero : ∀ a : ℕ, es (∅ : Finset V) x (a+1) = 0 := by
      intro a
      unfold es
      rw [powersetCard_eq_empty.mpr (by simp),sum_empty]
    rw [zero (j+1),zero i,zero j]
    simp
  | @insert h s hh ih =>
    have hs : ∀ v ∈ s, 0 ≤ x v := fun v hv => hx v (mem_insert_of_mem hv)
    have hpos : 0 ≤ x h := hx h (mem_insert_self _ _)
    have old (a b : ℕ) (hab : a ≤ b) := ih hs a b hab
    have nonneg := es_nonneg s x hs
    have step := es_insert s x h hh
    have h0 : es (insert h s) x 0 = es s x 0 := by rw [es_zero,es_zero]
    cases i with
    | zero =>
      rw [h0, show es (insert h s) x 1 = _ by exact step 0, step (j+1), step j]
      have lower := old 0 j (Nat.zero_le _)
      have cross := mul_nonneg hpos (mul_nonneg (nonneg 1) (nonneg j))
      have quad := mul_nonneg (mul_self_nonneg (x h)) (mul_nonneg (nonneg 0) (nonneg j))
      nlinarith only [lower,cross,quad]
    | succ i =>
      obtain ⟨j,rfl⟩ : ∃ n, j = n+1 := ⟨j-1, by omega⟩
      have hle : i ≤ j := by omega
      rw [step i,step (j+2),step (i+1),step (j+1)]
      have lower := old (i+1) (j+1) (by omega)
      have middle₁ := old i (j+1) (by omega)
      have middle₂ : es s x (i+1) * es s x (j+2) ≤ es s x (i+2) * es s x (j+1) := by
        by_cases eq : i = j
        · subst j; rw [mul_comm]
        · exact old (i+1) j (by omega)
      have middle := mul_le_mul_of_nonneg_left (middle₁.trans middle₂) hpos
      have quad := mul_le_mul_of_nonneg_left (old i j hle) (mul_self_nonneg (x h))
      nlinarith only [lower,middle,quad]

#print axioms es_cross

omit [DecidableEq V] in
theorem es_congr (s : Finset V) (k : ℕ) (x y : V → ℝ)
    (same : ∀ j ∈ s, x j = y j) : es s x k = es s y k := by
  apply sum_congr rfl
  intro A hA
  exact prod_congr rfl fun j hj => same j ((mem_powersetCard.mp hA).1 hj)

/-- Raising one coordinate cannot decrease the ratio e_(k+2)/e_(k+1).
Cross multiplication avoids making an exception for zero denominators. -/
theorem es_ratio_single (s : Finset V) (x y : V → ℝ) (j : V) (hj : j ∈ s)
    (nx : ∀ i ∈ s, 0 ≤ x i) (hxy : x j ≤ y j)
    (same : ∀ i ∈ s, i ≠ j → x i = y i) (k : ℕ) :
    es s x (k+2) * es s y (k+1) ≤ es s y (k+2) * es s x (k+1) := by
  classical
  let R := s.erase j
  have n : j ∉ R := by simp [R]
  have sub : R ⊆ s := erase_subset _ _
  have sameR (d : ℕ) : es R y d = es R x d :=
    (es_congr R d x y (fun i hi => same i (sub hi) (mem_erase.mp hi).1)).symm
  have step (d : ℕ) : es s x (d+1) = es R x (d+1) + x j * es R x d := by
    rw [← insert_erase hj]
    exact es_insert R x j n d
  have step' (d : ℕ) : es s y (d+1) = es R x (d+1) + y j * es R x d := by
    rw [← insert_erase hj, es_insert R y j n d, sameR, sameR]
  rw [step (k+1), step k, step' (k+1), step' k]
  have d := es_cross R x (fun i hi => nx i (sub hi)) k k le_rfl
  have p := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr d)
  nlinarith only [p]

#print axioms es_ratio_single

omit [DecidableEq V] in
theorem es_mono (s : Finset V) (x y : V → ℝ) (nx : ∀ i ∈ s, 0 ≤ x i)
    (xy : ∀ i ∈ s, x i ≤ y i) (k : ℕ) : es s x k ≤ es s y k := by
  apply sum_le_sum
  intro A hA
  have hsub := (mem_powersetCard.mp hA).1
  exact prod_le_prod (fun i hi => nx i (hsub hi)) (fun i hi => xy i (hsub hi))

/-- The ratio is monotone under a coordinatewise increase, provided the
starting denominator is nonzero. The crossed inequality avoids division. -/
theorem es_ratio_mono (s : Finset V) (x y : V → ℝ)
    (nx : ∀ i ∈ s, 0 ≤ x i) (xy : ∀ i ∈ s, x i ≤ y i) (k : ℕ)
    (denom : 0 < es s x (k+1)) :
    es s x (k+2) * es s y (k+1) ≤ es s y (k+2) * es s x (k+1) := by
  classical
  let z := fun D : Finset V => fun i : V => if i ∈ D then y i else x i
  have xz (D : Finset V) : ∀ i ∈ s, x i ≤ z D i := by
    intro i hi
    by_cases e : i ∈ D <;> simp [z,e,xy i hi]
  have hz (D : Finset V) : 0 < es s (z D) (k+1) :=
    denom.trans_le (es_mono s x (z D) nx (xz D) _)
  have P (D : Finset V) (sub : D ⊆ s) :
      es s x (k+2) * es s (z D) (k+1) ≤ es s (z D) (k+2) * es s x (k+1) := by
    induction D using Finset.induction_on with
    | empty => simp [z]
    | @insert j D hj ih =>
      have e := ih (fun i hi => sub (mem_insert_of_mem hi))
      have js := sub (mem_insert_self _ _)
      have step := es_ratio_single s (z D) (z (insert j D)) j js
        (fun i hi => (nx i hi).trans (xz D i hi))
        (by simpa [z,hj] using xy j js)
        (by intro i _ ne; simp [z,ne]) k
      have a := mul_le_mul_of_nonneg_right e (hz (insert j D)).le
      have b := mul_le_mul_of_nonneg_right step denom.le
      have c : (es s x (k+2) * es s (z (insert j D)) (k+1)) * es s (z D) (k+1) ≤
          (es s (z (insert j D)) (k+2) * es s x (k+1)) * es s (z D) (k+1) := by
        nlinarith only [a,b]
      exact le_of_mul_le_mul_right c (hz D)
  have eq (d : ℕ) : es s (z s) d = es s y d :=
    es_congr s d _ _ (by intro i hi; simp [z,hi])
  simpa only [eq] using P s (Subset.rfl)

#print axioms es_ratio_mono

omit [DecidableEq V] in
theorem es_pos_of_card (s : Finset V) (x : V → ℝ) (k : ℕ)
    (hx : ∀ i ∈ s, 0 < x i) (hk : k ≤ s.card) : 0 < es s x k := by
  classical
  obtain ⟨A,hA⟩ := powersetCard_nonempty.mpr hk
  exact sum_pos' (fun B hB => prod_nonneg fun i hi => (hx i ((mem_powersetCard.mp hB).1 hi)).le)
    ⟨A,hA,prod_pos fun i hi => hx i ((mem_powersetCard.mp hA).1 hi)⟩

theorem complement_mass_eq (s : Finset V) (x : V → ℝ) (k : ℕ)
    (hx : ∀ i ∈ s, 0 < x i) :
    (∑ A ∈ s.powersetCard k, ∏ j ∈ s \ A, x j) =
      (∏ j ∈ s, x j) * es s (fun j => (x j)⁻¹) k := by
  unfold es
  rw [mul_sum]
  apply sum_congr rfl
  intro A hA
  have sub := (mem_powersetCard.mp hA).1
  rw [prod_inv_distrib, ← div_eq_mul_inv]
  exact (eq_div_iff (prod_pos (fun i hi => hx i (sub hi))).ne').mpr (prod_sdiff sub)

/-- Once a positive reference profile pays the three-to-one swap cost,
every coordinatewise lighter positive profile pays it too. -/
theorem product_three_four_downward (s : Finset V) (x y : V → ℝ) (a : ℝ)
    (hx : ∀ i ∈ s, 0 < x i) (xy : ∀ i ∈ s, x i ≤ y i)
    (h :
      3 * (∑ P ∈ s.powersetCard 3, ∏ i ∈ s \ P, y i) ≤
        ∑ Q ∈ s.powersetCard 4, a * ∏ i ∈ s \ Q, y i) :
      3 * (∑ P ∈ s.powersetCard 3, ∏ i ∈ s \ P, x i) ≤
        ∑ Q ∈ s.powersetCard 4, a * ∏ i ∈ s \ Q, x i := by
  classical
  by_cases card : 3 ≤ s.card
  · have hy : ∀ i ∈ s, 0 < y i := fun i hi => (hx i hi).trans_le (xy i hi)
    have tpos : 0 < ∏ i ∈ s, y i := prod_pos hy
    have spos : 0 < ∏ i ∈ s, x i := prod_pos hx
    let u := fun i => (y i)⁻¹
    let v := fun i => (x i)⁻¹
    have nu : ∀ i ∈ s, 0 < u i := fun i hi => inv_pos.mpr (hy i hi)
    have uv : ∀ i ∈ s, u i ≤ v i := fun i hi => inv_anti₀ (hx i hi) (xy i hi)
    have den := es_pos_of_card s u 3 nu card
    have hmono := es_ratio_mono s u v (fun i hi => (nu i hi).le) uv 2 den
    rw [← mul_sum,complement_mass_eq s y 3 hy,complement_mass_eq s y 4 hy] at h
    rw [← mul_sum,complement_mass_eq s x 3 hx,complement_mass_eq s x 4 hx]
    change 3 * ((∏ i ∈ s, y i) * es s u 3) ≤ a * ((∏ i ∈ s, y i) * es s u 4) at h
    change 3 * ((∏ i ∈ s, x i) * es s v 3) ≤ a * ((∏ i ∈ s, x i) * es s v 4)
    have hu0 : (3 * es s u 3) * (∏ i ∈ s, y i) ≤ (a * es s u 4) * (∏ i ∈ s, y i) := by
      nlinarith only [h]
    have hu := le_of_mul_le_mul_right hu0 tpos
    have ha : 0 ≤ a := by
      by_contra hn
      have hz := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn) (es_nonneg s u (fun i hi => (nu i hi).le) 4)
      linarith
    have h₁ := mul_le_mul_of_nonneg_right hu
      (es_nonneg s v (fun i hi => (inv_pos.mpr (hx i hi)).le) 3)
    have h₂ := mul_le_mul_of_nonneg_left hmono ha
    have hv0 : (3 * es s v 3) * es s u 3 ≤ (a * es s v 4) * es s u 3 := by
      nlinarith only [h₁,h₂]
    have hv := mul_le_mul_of_nonneg_right (le_of_mul_le_mul_right hv0 den) spos.le
    nlinarith only [hv]
  · have h3 : s.powersetCard 3 = ∅ := powersetCard_eq_empty.mpr (by omega)
    have h4 : s.powersetCard 4 = ∅ := powersetCard_eq_empty.mpr (by omega)
    simp [h3,h4]

#print axioms product_three_four_downward
end UnionClosedWeights
