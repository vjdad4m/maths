import CardinalityLinearMaskCertificate
import CardinalityStableMaskLift

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pop7 (a : ℕ) : ℕ :=
  (if a.testBit 0 then 1 else 0) +
  (if a.testBit 1 then 1 else 0) +
  (if a.testBit 2 then 1 else 0) +
  (if a.testBit 3 then 1 else 0) +
  (if a.testBit 4 then 1 else 0) +
  (if a.testBit 5 then 1 else 0) +
  (if a.testBit 6 then 1 else 0)

theorem pop7_eq_card : ∀ a ∈ range 128, pop7 a = (decodeSubset 7 a).card := by decide

def reg14OrdScore (a : ℕ) : ℤ := 2 * (pop7 a : ℤ) - 7

def reg14IntScore (a : ℕ) : ℤ := 2 * (pop7 a : ℤ) * (pop7 a : ℤ) - 6 * (pop7 a : ℤ) - 7

theorem reg14OrdScore_eq :
    ∀ a ∈ range 128, reg14OrdScore a = maskWeightedOrdinary (fun _ => 1) (decodeSubset 7 a) := by
  decide

theorem reg14IntScore_eq :
    ∀ a ∈ range 128, reg14IntScore a = maskWeightedIntrinsic (fun _ => 1) (decodeSubset 7 a) := by
  decide

def c4Lb7 (k : ℕ) : ℕ :=
  match k with
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | 3 => 7
  | _ => 8

inductive Reg14MaskRow where
  | lower (a : ℕ)
  | upper (a : ℕ)
  | join (a b : ℕ)
  | present (a : ℕ)
  | absent (a : ℕ)
  | dc14
  | dc15
  | dc245
  | dc345
  | c4Ge (x : Fin 7) (b : ℕ)
  | c5Ge (x : Fin 7) (b : ℕ)
  | xy45 (x y : Fin 7)
  | nxy45 (x y : Fin 7)
  | c4xyGe (x y : Fin 7)
deriving DecidableEq

def reg14RowOffset : Reg14MaskRow → ℤ
  | .lower _ | .absent _ | .dc14 | .dc15 | .dc245 | .dc345 => 0
  | .upper _ | .join _ _ => 1
  | .present _ => -1
  | .c4Ge _ b | .c5Ge _ b => -(b : ℤ)
  | .xy45 _ _ => -8
  | .nxy45 _ _ => -6
  | .c4xyGe _ _ => -2

def reg14RowCoeff : Reg14MaskRow → ℕ → ℤ
  | .lower a, x | .present a, x => maskDelta a x
  | .upper a, x | .absent a, x => -maskDelta a x
  | .join a b, x => maskDelta (a ||| b) x - maskDelta a x - maskDelta b x
  | .dc14, x => if pop7 x = 4 then 1 else if pop7 x = 1 then -2 else 0
  | .dc15, x => if pop7 x = 5 then 5 else if pop7 x = 1 then -6 else 0
  | .dc245, x => if pop7 x = 4 then 3 else if pop7 x = 5 then 5 else if pop7 x = 2 then -4 else 0
  | .dc345, x => if pop7 x = 4 then 4 else if pop7 x = 5 then 15 else if pop7 x = 3 then -5 else 0
  | .c4Ge i _, x => if pop7 x = 4 ∧ x.testBit i.val then 1 else 0
  | .c5Ge i _, x => if pop7 x = 5 ∧ x.testBit i.val then 1 else 0
  | .xy45 i j, x =>
      if (pop7 x = 4 ∨ pop7 x = 5) ∧ x.testBit i.val ∧ x.testBit j.val then 1 else 0
  | .nxy45 i j, x =>
      if (pop7 x = 4 ∨ pop7 x = 5) ∧ !x.testBit i.val ∧ x.testBit j.val then 1 else 0
  | .c4xyGe i j, x =>
      if pop7 x = 4 ∧ x.testBit i.val ∧ x.testBit j.val then 1 else 0

def validReg14Row (c0 k : ℕ) (Yes No : List ℕ) : Reg14MaskRow → Bool
  | .lower a | .upper a => decide (a < 128)
  | .join a b => decide (a < 128 ∧ b < 128 ∧ (a ||| b) < 128)
  | .present a => decide (a < 128 ∧ a ∈ Yes)
  | .absent a => decide (a < 128 ∧ a ∈ No)
  | .dc14 | .dc15 | .dc245 | .dc345 => true
  | .c4Ge i b => decide (b = if c0 = 1 ∨ i.val < k then 8 else c4Lb7 k)
  | .c5Ge i b => decide (b = (if i.val < k then 6 else 4) ∧ (c0 = 1 ∨ i.val < k))
  | .xy45 i j => decide (i ≠ j ∧ j.val < k)
  | .nxy45 i j => decide (i ≠ j ∧ j.val < k)
  | .c4xyGe i j => decide (i.val < j.val ∧ (c0 = 1 ∨ i.val < k ∨ j.val < k))

def reg14CertOffset (R : List (Reg14MaskRow × ℕ)) : ℤ :=
  (R.map (fun e => (e.2 : ℤ) * reg14RowOffset e.1)).sum

def reg14CertCoeff (R : List (Reg14MaskRow × ℕ)) (a : ℕ) : ℤ :=
  (R.map (fun e => (e.2 : ℤ) * reg14RowCoeff e.1 a)).sum

def checkReg14Valid (c0 k : ℕ) (Yes No : List ℕ) (R : List (Reg14MaskRow × ℕ)) : Bool :=
  R.all (fun e => validReg14Row c0 k Yes No e.1)

def checkReg14Coeff (R : List (Reg14MaskRow × ℕ)) (d : ℕ) (w : ℕ → ℤ) : ℕ → Bool
  | 0 => true
  | n + 1 => decide (reg14CertCoeff R n = (d : ℤ) * w n) && checkReg14Coeff R d w n

private theorem checkReg14Coeff_sound (R : List (Reg14MaskRow × ℕ)) (d : ℕ) (w : ℕ → ℤ) :
    ∀ n : ℕ, checkReg14Coeff R d w n = true → ∀ a < n, reg14CertCoeff R a = (d : ℤ) * w a := by
  intro n
  induction n with
  | zero => intro _ a ha; omega
  | succ n ih =>
    intro h a ha
    simp only [checkReg14Coeff, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases heq : a = n
    · subst heq; exact h.1
    · exact ih h.2 a (by omega)

def rankCount7 (S : Finset ℕ) (r : ℕ) : ℕ :=
  (S.filter (fun a => pop7 a = r)).card

def c4At7 (S : Finset ℕ) (i : Fin 7) : ℕ :=
  (S.filter (fun a => pop7 a = 4 ∧ a.testBit i.val)).card

def c5At7 (S : Finset ℕ) (i : Fin 7) : ℕ :=
  (S.filter (fun a => pop7 a = 5 ∧ a.testBit i.val)).card

def c45XY7 (S : Finset ℕ) (i j : Fin 7) : ℕ :=
  (S.filter (fun a => (pop7 a = 4 ∨ pop7 a = 5) ∧ a.testBit i.val ∧ a.testBit j.val)).card

def c45NXY7 (S : Finset ℕ) (i j : Fin 7) : ℕ :=
  (S.filter (fun a => (pop7 a = 4 ∨ pop7 a = 5) ∧ !a.testBit i.val ∧ a.testBit j.val)).card

def c4XY7 (S : Finset ℕ) (i j : Fin 7) : ℕ :=
  (S.filter (fun a => pop7 a = 4 ∧ a.testBit i.val ∧ a.testBit j.val)).card

structure Reg14MaskHyp (c0 k : ℕ) (S : Finset ℕ) : Prop where
  sub : S ⊆ range 128
  cl : ∀ a ∈ S, ∀ b ∈ S, a ||| b ∈ S
  dc14 : 2 * rankCount7 S 1 ≤ rankCount7 S 4
  dc15 : 6 * rankCount7 S 1 ≤ 5 * rankCount7 S 5
  dc245 : 4 * rankCount7 S 2 ≤ 3 * rankCount7 S 4 + 5 * rankCount7 S 5
  dc345 : 5 * rankCount7 S 3 ≤ 4 * rankCount7 S 4 + 15 * rankCount7 S 5
  c4ge : ∀ i : Fin 7, (if c0 = 1 ∨ i.val < k then 8 else c4Lb7 k) ≤ c4At7 S i
  c5ge : ∀ i : Fin 7, c0 = 1 ∨ i.val < k → (if i.val < k then 6 else 4) ≤ c5At7 S i
  xy45 : ∀ i j : Fin 7, i ≠ j → j.val < k → 8 ≤ c45XY7 S i j
  nxy45 : ∀ i j : Fin 7, i ≠ j → j.val < k → 6 ≤ c45NXY7 S i j
  c4xy : ∀ i j : Fin 7, i.val < j.val → (c0 = 1 ∨ i.val < k ∨ j.val < k) → 2 ≤ c4XY7 S i j

private theorem sum_range_indicator_filter (S : Finset ℕ) (sub : S ⊆ range 128)
    (P : ℕ → Prop) [DecidablePred P] :
    (∑ x ∈ range 128, (if P x then (1 : ℤ) else 0) * maskIndicator S x) =
      ((S.filter P).card : ℤ) := by
  have eq1 : (∑ x ∈ range 128, (if P x then (1 : ℤ) else 0) * maskIndicator S x) =
      ∑ x ∈ range 128, if x ∈ S ∧ P x then (1 : ℤ) else 0 := by
    apply sum_congr rfl
    intro x _
    by_cases hP : P x <;> by_cases hS : x ∈ S <;> simp [maskIndicator, hP, hS]
  rw [eq1, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext x
  simp only [mem_filter]
  constructor
  · rintro ⟨_, hS, hP⟩; exact ⟨hS, hP⟩
  · rintro ⟨hS, hP⟩; exact ⟨sub hS, hS, hP⟩

private theorem sum_mask_delta128 (S : Finset ℕ) (a : ℕ) (ha : a < 128) :
    (∑ x ∈ range 128, maskDelta a x * maskIndicator S x) = maskIndicator S a := by
  unfold maskDelta
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq']
  simp [mem_range.mpr ha]

private theorem valid_reg14_row_nonneg (c0 k : ℕ) (S : Finset ℕ) (Yes No : List ℕ)
    (H : Reg14MaskHyp c0 k S) (yp : ∀ a ∈ Yes, a ∈ S) (np : ∀ a ∈ No, a ∉ S)
    (row : Reg14MaskRow) (valid : validReg14Row c0 k Yes No row = true) :
    0 ≤ reg14RowOffset row + ∑ x ∈ range 128, reg14RowCoeff row x * maskIndicator S x := by
  cases row with
  | lower a =>
    have am : a < 128 := of_decide_eq_true valid
    simp only [reg14RowOffset, reg14RowCoeff, sum_mask_delta128 S a am, zero_add]
    by_cases t : a ∈ S <;> simp [maskIndicator, t]
  | upper a =>
    have am : a < 128 := of_decide_eq_true valid
    rw [reg14RowOffset]
    simp only [reg14RowCoeff, neg_mul, sum_neg_distrib, sum_mask_delta128 S a am]
    by_cases t : a ∈ S <;> simp [maskIndicator, t]
  | join a b =>
    obtain ⟨ha, hb, hab⟩ : a < 128 ∧ b < 128 ∧ (a ||| b) < 128 := of_decide_eq_true valid
    rw [reg14RowOffset]
    simp only [reg14RowCoeff, sub_mul, sum_sub_distrib,
      sum_mask_delta128 S a ha, sum_mask_delta128 S b hb, sum_mask_delta128 S (a ||| b) hab]
    by_cases ap : a ∈ S <;> by_cases bp : b ∈ S
    · simp [maskIndicator, ap, bp, H.cl a ap b bp]
    · simp [maskIndicator, ap, bp]; omega
    · simp [maskIndicator, ap, bp]; omega
    · by_cases u : a ||| b ∈ S <;> simp [maskIndicator, ap, bp, u]
  | present a =>
    obtain ⟨ha, ay⟩ : a < 128 ∧ a ∈ Yes := of_decide_eq_true valid
    simp only [reg14RowOffset, reg14RowCoeff, sum_mask_delta128 S a ha]
    simp [maskIndicator, yp a ay]
  | absent a =>
    obtain ⟨ha, an⟩ : a < 128 ∧ a ∈ No := of_decide_eq_true valid
    rw [reg14RowOffset]
    simp only [reg14RowCoeff, neg_mul, sum_neg_distrib, sum_mask_delta128 S a ha]
    simp [maskIndicator, np a an]
  | dc14 =>
    have hsplit : (∑ x ∈ range 128, reg14RowCoeff .dc14 x * maskIndicator S x) =
        (rankCount7 S 4 : ℤ) - 2 * (rankCount7 S 1 : ℤ) := by
      have eq1 : (∑ x ∈ range 128, reg14RowCoeff .dc14 x * maskIndicator S x) =
          (∑ x ∈ range 128, (if pop7 x = 4 then (1 : ℤ) else 0) * maskIndicator S x) -
          2 * (∑ x ∈ range 128, (if pop7 x = 1 then (1 : ℤ) else 0) * maskIndicator S x) := by
        rw [mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro x _
        unfold reg14RowCoeff
        by_cases h4 : pop7 x = 4
        · simp [h4]
        · by_cases h1 : pop7 x = 1 <;> simp [h4, h1]
      rw [eq1, sum_range_indicator_filter S H.sub, sum_range_indicator_filter S H.sub]
      rfl
    rw [reg14RowOffset, zero_add, hsplit]
    have := H.dc14; omega
  | dc15 =>
    have hsplit : (∑ x ∈ range 128, reg14RowCoeff .dc15 x * maskIndicator S x) =
        5 * (rankCount7 S 5 : ℤ) - 6 * (rankCount7 S 1 : ℤ) := by
      have eq1 : (∑ x ∈ range 128, reg14RowCoeff .dc15 x * maskIndicator S x) =
          5 * (∑ x ∈ range 128, (if pop7 x = 5 then (1 : ℤ) else 0) * maskIndicator S x) -
          6 * (∑ x ∈ range 128, (if pop7 x = 1 then (1 : ℤ) else 0) * maskIndicator S x) := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro x _
        unfold reg14RowCoeff
        by_cases h5 : pop7 x = 5
        · simp [h5]
        · by_cases h1 : pop7 x = 1 <;> simp [h5, h1]
      rw [eq1, sum_range_indicator_filter S H.sub, sum_range_indicator_filter S H.sub]
      rfl
    rw [reg14RowOffset, zero_add, hsplit]
    have := H.dc15; omega
  | dc245 =>
    have hsplit : (∑ x ∈ range 128, reg14RowCoeff .dc245 x * maskIndicator S x) =
        3 * (rankCount7 S 4 : ℤ) + 5 * (rankCount7 S 5 : ℤ) - 4 * (rankCount7 S 2 : ℤ) := by
      have eq1 : (∑ x ∈ range 128, reg14RowCoeff .dc245 x * maskIndicator S x) =
          3 * (∑ x ∈ range 128, (if pop7 x = 4 then (1 : ℤ) else 0) * maskIndicator S x) +
          5 * (∑ x ∈ range 128, (if pop7 x = 5 then (1 : ℤ) else 0) * maskIndicator S x) -
          4 * (∑ x ∈ range 128, (if pop7 x = 2 then (1 : ℤ) else 0) * maskIndicator S x) := by
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        apply sum_congr rfl
        intro x _
        unfold reg14RowCoeff
        by_cases h4 : pop7 x = 4
        · simp [h4]
        · by_cases h5 : pop7 x = 5
          · simp [h5]
          · by_cases h2 : pop7 x = 2 <;> simp [h4, h5, h2]
      rw [eq1, sum_range_indicator_filter S H.sub, sum_range_indicator_filter S H.sub,
          sum_range_indicator_filter S H.sub]
      rfl
    rw [reg14RowOffset, zero_add, hsplit]
    have := H.dc245; omega
  | dc345 =>
    have hsplit : (∑ x ∈ range 128, reg14RowCoeff .dc345 x * maskIndicator S x) =
        4 * (rankCount7 S 4 : ℤ) + 15 * (rankCount7 S 5 : ℤ) - 5 * (rankCount7 S 3 : ℤ) := by
      have eq1 : (∑ x ∈ range 128, reg14RowCoeff .dc345 x * maskIndicator S x) =
          4 * (∑ x ∈ range 128, (if pop7 x = 4 then (1 : ℤ) else 0) * maskIndicator S x) +
          15 * (∑ x ∈ range 128, (if pop7 x = 5 then (1 : ℤ) else 0) * maskIndicator S x) -
          5 * (∑ x ∈ range 128, (if pop7 x = 3 then (1 : ℤ) else 0) * maskIndicator S x) := by
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        apply sum_congr rfl
        intro x _
        unfold reg14RowCoeff
        by_cases h4 : pop7 x = 4
        · simp [h4]
        · by_cases h5 : pop7 x = 5
          · simp [h5]
          · by_cases h3 : pop7 x = 3 <;> simp [h4, h5, h3]
      rw [eq1, sum_range_indicator_filter S H.sub, sum_range_indicator_filter S H.sub,
          sum_range_indicator_filter S H.sub]
      rfl
    rw [reg14RowOffset, zero_add, hsplit]
    have := H.dc345; omega
  | c4Ge i b =>
    have hb : b = if c0 = 1 ∨ i.val < k then 8 else c4Lb7 k := of_decide_eq_true valid
    rw [reg14RowOffset, hb]
    have hsum := sum_range_indicator_filter S H.sub (fun x => pop7 x = 4 ∧ x.testBit i.val)
    change 0 ≤ -(↑(if c0 = 1 ∨ i.val < k then 8 else c4Lb7 k) : ℤ) +
      ∑ x ∈ range 128, (if pop7 x = 4 ∧ x.testBit i.val then (1 : ℤ) else 0) * maskIndicator S x
    rw [hsum]
    have := H.c4ge i; unfold c4At7 at this; omega
  | c5Ge i b =>
    obtain ⟨hb, hi⟩ : b = (if i.val < k then 6 else 4) ∧ (c0 = 1 ∨ i.val < k) := of_decide_eq_true valid
    rw [reg14RowOffset, hb]
    have hsum := sum_range_indicator_filter S H.sub (fun x => pop7 x = 5 ∧ x.testBit i.val)
    change 0 ≤ -((if i.val < k then (6 : ℕ) else 4 : ℕ) : ℤ) +
      ∑ x ∈ range 128, (if pop7 x = 5 ∧ x.testBit i.val then (1 : ℤ) else 0) * maskIndicator S x
    rw [hsum]
    have := H.c5ge i hi; unfold c5At7 at this; omega
  | xy45 i j =>
    obtain ⟨hne, hj⟩ : i ≠ j ∧ j.val < k := of_decide_eq_true valid
    rw [reg14RowOffset]
    have hsum := sum_range_indicator_filter S H.sub
      (fun x => (pop7 x = 4 ∨ pop7 x = 5) ∧ x.testBit i.val ∧ x.testBit j.val)
    change 0 ≤ -(8 : ℤ) +
      ∑ x ∈ range 128, (if (pop7 x = 4 ∨ pop7 x = 5) ∧ x.testBit i.val ∧ x.testBit j.val then (1 : ℤ) else 0) * maskIndicator S x
    rw [hsum]
    have := H.xy45 i j hne hj; unfold c45XY7 at this; omega
  | nxy45 i j =>
    obtain ⟨hne, hj⟩ : i ≠ j ∧ j.val < k := of_decide_eq_true valid
    rw [reg14RowOffset]
    have hsum := sum_range_indicator_filter S H.sub
      (fun x => (pop7 x = 4 ∨ pop7 x = 5) ∧ !x.testBit i.val ∧ x.testBit j.val)
    change 0 ≤ -(6 : ℤ) +
      ∑ x ∈ range 128, (if (pop7 x = 4 ∨ pop7 x = 5) ∧ !x.testBit i.val ∧ x.testBit j.val then (1 : ℤ) else 0) * maskIndicator S x
    rw [hsum]
    have := H.nxy45 i j hne hj; unfold c45NXY7 at this; omega
  | c4xyGe i j =>
    obtain ⟨hlt, hij⟩ : i.val < j.val ∧ (c0 = 1 ∨ i.val < k ∨ j.val < k) := of_decide_eq_true valid
    rw [reg14RowOffset]
    have hsum := sum_range_indicator_filter S H.sub
      (fun x => pop7 x = 4 ∧ x.testBit i.val ∧ x.testBit j.val)
    change 0 ≤ -(2 : ℤ) +
      ∑ x ∈ range 128, (if pop7 x = 4 ∧ x.testBit i.val ∧ x.testBit j.val then (1 : ℤ) else 0) * maskIndicator S x
    rw [hsum]
    have := H.c4xy i j hlt hij; unfold c4XY7 at this; omega

private theorem list_sum_reg14_decomp (S : Finset ℕ) (R : List (Reg14MaskRow × ℕ)) :
    (R.map (fun e => (e.2 : ℤ) * (reg14RowOffset e.1 +
      ∑ a ∈ range 128, reg14RowCoeff e.1 a * maskIndicator S a))).sum =
      reg14CertOffset R + ∑ a ∈ range 128, reg14CertCoeff R a * maskIndicator S a := by
  induction R with
  | nil => simp [reg14CertOffset, reg14CertCoeff]
  | cons e R ih =>
    simp only [List.map_cons, List.sum_cons, ih, reg14CertOffset, reg14CertCoeff]
    have hsum : (∑ a ∈ range 128, ((e.2 : ℤ) * reg14RowCoeff e.1 a +
        (R.map (fun e' => (e'.2 : ℤ) * reg14RowCoeff e'.1 a)).sum) * maskIndicator S a) =
        (e.2 : ℤ) * (∑ a ∈ range 128, reg14RowCoeff e.1 a * maskIndicator S a) +
        ∑ a ∈ range 128, (R.map (fun e' => (e'.2 : ℤ) * reg14RowCoeff e'.1 a)).sum * maskIndicator S a := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl; intro a _; ring
    rw [hsum]; ring

theorem reg14_linear_certificate (c0 k : ℕ) (S : Finset ℕ) (Yes No : List ℕ) (w : ℕ → ℤ)
    (R : List (Reg14MaskRow × ℕ)) (d : ℕ)
    (H : Reg14MaskHyp c0 k S) (yp : ∀ a ∈ Yes, a ∈ S) (np : ∀ a ∈ No, a ∉ S)
    (valid : checkReg14Valid c0 k Yes No R = true)
    (dpos : 0 < d) (off : reg14CertOffset R < (d : ℤ))
    (matchCoeff : checkReg14Coeff R d w 128 = true) :
    0 ≤ ∑ a ∈ S, w a := by
  classical
  have hvalid : ∀ e ∈ R, validReg14Row c0 k Yes No e.1 = true := by
    intro e he; exact List.all_eq_true.mp valid e he
  have hmc : ∀ a ∈ range 128, reg14CertCoeff R a = (d : ℤ) * w a := fun a ha =>
    checkReg14Coeff_sound R d w 128 matchCoeff a (mem_range.mp ha)
  have yes : 0 ≤ (R.map (fun e => (e.2 : ℤ) * (reg14RowOffset e.1 +
      ∑ a ∈ range 128, reg14RowCoeff e.1 a * maskIndicator S a))).sum := by
    apply List.sum_nonneg
    intro z hz
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
    exact Int.mul_nonneg (Int.natCast_nonneg _)
      (valid_reg14_row_nonneg c0 k S Yes No H yp np e.1 (hvalid e he))
  rw [list_sum_reg14_decomp] at yes
  have comp : (∑ a ∈ range 128, reg14CertCoeff R a * maskIndicator S a) =
      (d : ℤ) * (∑ a ∈ S, w a) := by
    calc
      _ = ∑ a ∈ range 128, ((d : ℤ) * w a) * maskIndicator S a :=
        sum_congr rfl (fun a am => by rw [hmc a am])
      _ = (d : ℤ) * (∑ a ∈ range 128, if a ∈ S then w a else 0) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro a _
        by_cases h : a ∈ S <;> simp [maskIndicator, h]
      _ = _ := by
        rw [← sum_filter, show (range 128).filter (fun a => a ∈ S) = S from
          Subset.antisymm (fun _ h => (mem_filter.mp h).2) (fun a aS => mem_filter.mpr ⟨H.sub aS, aS⟩)]
  rw [comp] at yes
  by_contra! bad
  have neg := Int.mul_le_mul_of_nonneg_left (show (∑ a ∈ S, w a) ≤ -1 by omega)
    (show (0 : ℤ) ≤ (d : ℤ) by omega)
  rw [mul_neg_one] at neg
  omega

#print axioms reg14_linear_certificate
end UnionClosedBoundary
