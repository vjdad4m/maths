import BinaryReduction

/-!
# Erdős 64. A rectangular version of the radius-one argument

Take any independent set of cubic vertices as columns. Rows need at most
three neighbours in that set. There is no minimality hypothesis. In particular
edges entirely outside the independent set do not enter the calculation.
-/

namespace Erdos64
open Finset
open scoped symmDiff Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]

private theorem rounded_product (x y : ℕ) : x * y ≤ (x+y)^2 / 4 := by
  have h : 4 * (x*y) ≤ (x+y)^2 := by
    rcases Nat.le_total x y with e | e
    · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le e
      rw [hz]
      nlinarith [Nat.zero_le (z*z)]
    · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le e
      rw [hz]
      nlinarith [Nat.zero_le (z*z)]
  omega

/-- Rounding inside the sum matters for odd code sizes. -/
theorem rounded_plotkin {t : ℕ} (f : B → Finset A)
    (hd : ∀ i j, i ≠ j → t ≤ #(f i ∆ f j)) :
    Fintype.card B * (Fintype.card B * t) ≤
      2 * (Fintype.card A * (Fintype.card B ^ 2 / 4)) + Fintype.card B * t := by
  have h (a : A) : (∑ i, bit f a i) + (∑ j, gap f a j) = Fintype.card B := by
    rw [← sum_add_distrib, sum_const_nat (m := 1), card_univ, Nat.mul_one]
    intro i _
    by_cases hi : a ∈ f i <;> simp [bit, gap, hi]
  have u := sum_mono_nat (s := (univ : Finset A))
    (fun a _ => rounded_product (∑ i, bit f a i) (∑ j, gap f a j))
  simp only [h] at u
  rw [sum_const_nat (m := Fintype.card B ^ 2 / 4) (fun _ _ => rfl), card_univ] at u
  have l (i : B) : Fintype.card B * t ≤ (∑ j, #(f i ∆ f j)) + t := by
    have h' (j : B) : t ≤ #(f i ∆ f j) + if j = i then t else 0 := by
      by_cases e : j = i
      · simp [e]
      · simpa [e] using hd i j (Ne.symm e)
    have e := sum_mono_nat (s := (univ : Finset B)) (fun j _ => h' j)
    rw [sum_const_nat (m := t) (fun _ _ => rfl), card_univ, sum_add_distrib] at e
    simpa using e
  have ll := sum_mono_nat (s := (univ : Finset B)) (fun i _ => l i)
  rw [sum_const_nat (m := Fintype.card B * t) (fun _ _ => rfl), card_univ,
    sum_add_distrib, sum_const_nat (m := t) (fun _ _ => rfl), card_univ, pair_sum] at ll
  exact ll.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 u) _)

def RectangularTest (a d t : ℕ) : Prop :=
  let k := (a+d) / 2^d + 1
  k * (k*t) ≤ 2 * (a * (k^2 / 4)) + k*t

instance (a d t : ℕ) : Decidable (RectangularTest a d t) := by
  unfold RectangularTest
  exact inferInstanceAs (Decidable (_ ≤ _))

/-- For an a by (a+d) incidence relation, one radius-one list has at
least floor((a+d)/2^d)+1 elements. Apply the rounded bound to a sublist
of exactly that size, with no full-rank assumption. -/
theorem rectangular {t d : ℕ} (he : t % 2 = 0) (ex : Exclusion 2 (t-2))
    (R : A → B → Prop) (hb : Fintype.card B = Fintype.card A + d)
    (hc : ∀ a, #(col R a) = 3) (hr : ∀ b, #(row R univ b) ≤ 3)
    (hfree : ¬ HasBipartitePowerCycle R) : RectangularTest (Fintype.card A) d t := by
  let k := Fintype.card B / 2^d
  have hy : ∃ y, k+1 ≤ #(sphere R y) := by
    by_contra! hn
    have h := sum_mono_nat (s := (univ : Finset (Finset B))) (g := fun _ => k)
      (fun y _ => Nat.le_of_lt_succ (hn y))
    rw [sphere_total, sum_const_nat (m := k) (fun _ _ => rfl), card_univ,
      Fintype.card_finset, Fintype.card_finset, hb, pow_add, Nat.mul_assoc] at h
    have p : 0 < (2:ℕ) ^ Fintype.card A := Nat.pow_pos (by decide)
    have h' := Nat.le_of_mul_le_mul_left h p
    have h'' : 2^d * k ≤ Fintype.card B := by
      exact Nat.mul_div_le _ _
    omega
  obtain ⟨y,hy⟩ := hy
  obtain ⟨s,hs,sz⟩ := exists_subset_card_eq hy
  have hd (i j : ↥s) (hne : i ≠ j) : t ≤ #(i.val ∆ j.val) := by
    apply small_syndrome he hc hr hfree ex
    · exact symmDiff_nonempty.mpr (fun e => hne (Subtype.ext e))
    · rw [syn_add]
      exact diff_close (mem_filter.mp (hs i.property)).2 (mem_filter.mp (hs j.property)).2
  have hu := rounded_plotkin (fun i : ↥s => i.val) hd
  simpa only [Fintype.card_coe, sz, k, hb, RectangularTest] using hu

variable {V : Type} [Fintype V]

/-- If the rounded bound fails for a columns, every independent set in
a cubic graph on 2a+d vertices has size strictly less than a. -/
theorem independent_bound {a d t : ℕ} (he : t % 2 = 0) (ex : Exclusion 2 (t-2))
    (bad : ¬ RectangularTest a d t) (hn : Fintype.card V = 2*a+d)
    (E : V → V → Prop) (hs : ∀ v w, E v w → E w v)
    (hd : ∀ v, degree univ E v = 3) (hfree : ¬ HasPowerCycle univ E)
    (s : Finset V) (hi : ∀ x ∈ s, ∀ y ∈ s, ¬ E x y) : #s < a := by
  by_contra! h
  obtain ⟨u,hu,ha⟩ := exists_subset_card_eq h
  let p (x : V) := x ∈ u
  let q (x : V) := ¬ p x
  have e : side p = u := by ext x; simp [side,p]
  have hsize : Fintype.card ↥(side p) = a := by rw [Fintype.card_coe, e, ha]
  have hb : Fintype.card ↥(side q) = Fintype.card ↥(side p) + d := by
    have H : Fintype.card ↥(side p) + Fintype.card ↥(side q) = Fintype.card V := side_size p
    omega
  let R (x : ↥(side p)) (y : ↥(side q)) := E x.val y.val
  have hc (x : ↥(side p)) : #(col R x) = 3 := by
    have hx : ∀ w, E x.val w → q w :=
      fun w hw hp => hi _ (hu (side_mem x)) _ (hu hp) hw
    exact (side_degree q E x.val hx).trans (hd x.val)
  have hr (y : ↥(side q)) : #(row R univ y) ≤ 3 := by
    rw [← hd y.val]
    refine le_trans ?_ (side_degree_le p E y.val)
    exact card_le_card (fun x hx => mem_filter.mpr
      ⟨mem_univ _,hs _ _ (mem_filter.mp hx).2⟩)
  have hf : ¬ HasBipartitePowerCycle R := by
    intro hc'
    apply hfree
    refine interleave Subtype.val Subtype.val Subtype.val_injective Subtype.val_injective ?_
      hs (fun _ _ h' => h') hc'
    intro x y hxy
    exact side_mem y (hxy ▸ side_mem x)
  apply bad
  simpa only [hsize] using rectangular he ex R hb hc hr hf

/-- At order 2a+2 from 6 to 130 this gives α ≤ n/2 − 2.
At order 2a+4 from 28 to 104 this gives α ≤ n/2 − 3.
Neither consequence assumes a minimum-order counterexample. -/
theorem independence_32 {a d : ℕ} (ex : Exclusion 2 32)
    (h : (d = 2 ∧ 2 ≤ a ∧ a ≤ 64) ∨ (d = 4 ∧ 12 ≤ a ∧ a ≤ 50))
    (hn : Fintype.card V = 2*a+d)
    (E : V → V → Prop) (hs : ∀ v w, E v w → E w v)
    (hd : ∀ v, degree univ E v = 3) (hfree : ¬ HasPowerCycle univ E)
    (s : Finset V) (hi : ∀ x ∈ s, ∀ y ∈ s, ¬ E x y) : #s < a := by
  refine independent_bound (t := 34) (by decide) ex ?_ hn E hs hd hfree s hi
  rcases h with ⟨rfl,l,u⟩ | ⟨rfl,l,u⟩
  · have table : ∀ i : Fin 65, 2 ≤ i.val → ¬ RectangularTest i.val 2 34 := by decide
    exact table ⟨a,by omega⟩ l
  · have table : ∀ i : Fin 51, 12 ≤ i.val → ¬ RectangularTest i.val 4 34 := by decide
    exact table ⟨a,by omega⟩ l

/-- Corresponding thresholds 136 and 110 under exclusion through 34. -/
theorem independence_34 {a d : ℕ} (ex : Exclusion 2 34)
    (h : (d = 2 ∧ 2 ≤ a ∧ a ≤ 67) ∨ (d = 4 ∧ 12 ≤ a ∧ a ≤ 53))
    (hn : Fintype.card V = 2*a+d)
    (E : V → V → Prop) (hs : ∀ v w, E v w → E w v)
    (hd : ∀ v, degree univ E v = 3) (hfree : ¬ HasPowerCycle univ E)
    (s : Finset V) (hi : ∀ x ∈ s, ∀ y ∈ s, ¬ E x y) : #s < a := by
  refine independent_bound (t := 36) (by decide) ex ?_ hn E hs hd hfree s hi
  rcases h with ⟨rfl,l,u⟩ | ⟨rfl,l,u⟩
  · have table : ∀ i : Fin 68, 2 ≤ i.val → ¬ RectangularTest i.val 2 36 := by decide
    exact table ⟨a,by omega⟩ l
  · have table : ∀ i : Fin 54, 12 ≤ i.val → ¬ RectangularTest i.val 4 36 := by decide
    exact table ⟨a,by omega⟩ l

#print axioms rectangular
#print axioms independent_bound
#print axioms independence_32
#print axioms independence_34
end
end Erdos64
