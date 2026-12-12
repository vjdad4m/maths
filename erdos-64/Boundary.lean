import Rectangular

/-!
# The case of equality with 68 columns and 70 rows

Assume exclusion through 34. At distance 36 the rounded Plotkin inequality
can hold with equality for 18 words in 68 coordinates. Force one syndrome
coordinate to be constant by omitting its unit shift from each ball. A list
of 18 must still exist. Equality would balance every coordinate nine to nine,
contradicting a row with three ones.
-/

namespace Erdos64
open Finset
open scoped symmDiff Classical
noncomputable section
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

private theorem balanced (f : I → Finset A)
    (ha : Fintype.card A = 68) (hi : Fintype.card I = 18)
    (hd : ∀ i j, i ≠ j → 36 ≤ #(f i ∆ f j)) (a : A) :
    (∑ i, bit f a i) = 9 := by
  let w (v : A) := ∑ i, bit f v i
  let z (v : A) := ∑ i, gap f v i
  let m (v : A) := w v * z v
  have add (v : A) : w v + z v = 18 := by
    unfold w z
    rw [← sum_add_distrib, sum_const_nat (m := 1), card_univ, hi]
    intro i _
    by_cases e : v ∈ f i <;> simp [bit,gap,e]
  have table : ∀ x : Fin 19, x.val * (18-x.val) ≤ 81 ∧
      (81 ≤ x.val * (18-x.val) → x.val = 9) := by decide
  have bound (v : A) : m v ≤ 81 ∧ (81 ≤ m v → w v = 9) := by
    have e := add v
    unfold m
    rw [show z v = 18-w v by omega]
    exact table ⟨w v,by omega⟩
  have h (i : I) : 18 * 36 ≤ (∑ j, #(f i ∆ f j)) + 36 := by
    have e (j : I) : 36 ≤ #(f i ∆ f j) + if j = i then 36 else 0 := by
      by_cases e : j = i
      · simp [e]
      · simpa [e] using hd i j (Ne.symm e)
    have h' := sum_mono_nat (s := (univ : Finset I)) (fun j _ => e j)
    rw [sum_const_nat (m := 36) (fun _ _ => rfl), card_univ, hi, sum_add_distrib] at h'
    simpa using h'
  have l := sum_mono_nat (s := (univ : Finset I)) (fun i _ => h i)
  rw [sum_const_nat (m := 18 * 36) (fun _ _ => rfl), card_univ,
    sum_add_distrib, sum_const_nat (m := 36) (fun _ _ => rfl), card_univ, hi, pair_sum] at l
  change 18 * (18 * 36) ≤ 2 * (∑ v, m v) + 18 * 36 at l
  have u := sum_mono_nat (s := univ.erase a) (f := m) (g := fun _ => 81)
    (fun v _ => (bound v).1)
  rw [sum_const_nat (m := 81) (fun _ _ => rfl), card_erase_of_mem (mem_univ a),
    card_univ, ha] at u
  rw [← add_sum_erase univ m (mem_univ a)] at l
  exact (bound a).2 (by omega)

private theorem restricted_list (R : A → B → Prop)
    (ha : Fintype.card A = 68) (hb : Fintype.card B = 70) (b : B) :
    ∃ (y : Finset B) (s : Finset (Finset A)), #s = 18 ∧ s ⊆ sphere R y ∧
      ∀ x ∈ s, (b ∈ syn R x ↔ b ∈ y) := by
  let omitAt (y : Finset B) := univ.filter (fun x => syn R x ∆ {b} = y)
  have total : (∑ y, #(omitAt y)) = 2^68 := by
    simp only [omitAt, card_filter]
    rw [sum_comm]
    simp [Fintype.card_finset,ha]
  have good : ∃ y, 18 ≤ #(sphere R y \ omitAt y) := by
    by_contra! h
    have cap (y : Finset B) : #(sphere R y) ≤ 17 + #(omitAt y) := by
      have h1 := card_sdiff_add_card_inter (sphere R y) (omitAt y)
      have h2 := card_le_card (inter_subset_right (s₁ := sphere R y) (s₂ := omitAt y))
      have h3 := h y
      omega
    have u := sum_mono_nat (s := (univ : Finset (Finset B))) (fun y _ => cap y)
    rw [sphere_total, sum_add_distrib, total, sum_const_nat (m := 17) (fun _ _ => rfl),
      card_univ, Fintype.card_finset, Fintype.card_finset, ha, hb] at u
    omega
  obtain ⟨y,hy⟩ := good
  obtain ⟨s,hs,sz⟩ := exists_subset_card_eq hy
  refine ⟨y,s,sz,fun _ hx => (mem_sdiff.mp (hs hx)).1,?_⟩
  intro x hx
  obtain ⟨hx',hx''⟩ := mem_sdiff.mp (hs hx)
  have h := (mem_filter.mp hx').2
  have hno : b ∉ syn R x ∆ y := by
    intro hin
    have e : ({b} : Finset B) = syn R x ∆ y :=
      eq_of_subset_of_card_le (singleton_subset_iff.mpr hin) (by simpa using h)
    apply hx''
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [e]
    ext i
    by_cases hi : i ∈ syn R x <;> by_cases hj : i ∈ y <;> simp [mem_symmDiff,hi,hj]
  by_cases hi : b ∈ syn R x <;> by_cases hj : b ∈ y <;>
    simp_all only [mem_symmDiff,hi,hj,not_true_eq_false,not_false_eq_true,
      true_and,false_and,or_false,false_or,iff_self]

theorem no_68_by_70 (ex : Exclusion 2 34) (R : A → B → Prop)
    (ha : Fintype.card A = 68) (hb : Fintype.card B = 70)
    (hc : ∀ a, #(col R a) = 3) (hr : ∀ b, #(row R univ b) ≤ 3)
    (hf : ¬ HasBipartitePowerCycle R) : False := by
  have full : ∃ b, #(row R univ b) = 3 := by
    by_contra! h
    have l (b : B) : #(row R univ b) ≤ 2 := by
      have := hr b
      have := h b
      omega
    have u := sum_mono_nat (s := (univ : Finset B)) (fun b _ => l b)
    have total : (∑ b, #(row R univ b)) = 68 * 3 := by
      simp only [row, card_filter]
      rw [sum_comm, sum_const_nat (m := 3), card_univ,ha]
      intro a _
      simpa only [col,card_filter] using hc a
    rw [total,sum_const_nat (m := 2) (fun _ _ => rfl),card_univ,hb] at u
    omega
  obtain ⟨b,hb'⟩ := full
  obtain ⟨y,s,sz,hs,fix⟩ := restricted_list R ha hb b
  have hd (i j : ↥s) (hne : i ≠ j) : 36 ≤ #(i.val ∆ j.val) := by
    apply small_syndrome (t := 36) (by decide) hc hr hf ex
    · exact symmDiff_nonempty.mpr (fun e => hne (Subtype.ext e))
    · rw [syn_add]
      exact diff_close (mem_filter.mp (hs i.property)).2 (mem_filter.mp (hs j.property)).2
  have hi : Fintype.card ↥s = 18 := by simpa using sz
  let f (i : ↥s) := i.val
  have eq := balanced f ha hi hd
  have sum : (∑ i : ↥s, #(row R (f i) b)) = 3 * 9 := by
    have h (i : ↥s) : #(row R (f i) b) = ∑ a ∈ row R univ b, bit f a i := by
      have e : row R (f i) b = (row R univ b).filter (fun a => a ∈ f i) := by
        ext a
        simp [row,and_comm]
      rw [e,card_filter]
      rfl
    simp only [h]
    rw [sum_comm,sum_const_nat (m := 9) (fun a _ => eq a),hb']
  have parity (i : ↥s) : #(row R (f i) b) =
      2 * (#(row R (f i) b) / 2) + (if b ∈ y then 1 else 0) := by
    have t := fix i.val i.property
    change b ∈ syn R (f i) ↔ b ∈ y at t
    simp only [syn,mem_filter,mem_univ,true_and] at t
    by_cases h : b ∈ y
    · rw [if_pos h]
      have := t.mpr h
      omega
    · rw [if_neg h]
      have hmod : #(row R (f i) b) % 2 ≠ 1 := fun e => h (t.mp e)
      have hz : #(row R (f i) b) % 2 = 0 := by omega
      omega
  have e := sum_congr (s₁ := (univ : Finset ↥s)) rfl (fun i _ => parity i)
  rw [sum,sum_add_distrib,← mul_sum,sum_const_nat (m := if b ∈ y then 1 else 0)
    (fun _ _ => rfl),card_univ,hi] at e
  split at e <;> omega

theorem independence_138 {V : Type} [Fintype V] (ex : Exclusion 2 34)
    (hn : Fintype.card V = 138)
    (E : V → V → Prop) (hs : ∀ v w, E v w → E w v)
    (hd : ∀ v, degree univ E v = 3) (hfree : ¬ HasPowerCycle univ E)
    (s : Finset V) (hi : ∀ x ∈ s, ∀ y ∈ s, ¬ E x y) : #s < 68 := by
  by_contra! h
  obtain ⟨u,hu,ha⟩ := exists_subset_card_eq h
  let p (x : V) := x ∈ u
  let q (x : V) := ¬ p x
  have e : side p = u := by ext x; simp [side,p]
  have hsize : Fintype.card ↥(side p) = 68 := by rw [Fintype.card_coe, e, ha]
  have hb : Fintype.card ↥(side q) = 70 := by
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
  exact no_68_by_70 ex R hsize hb hc hr hf

#print axioms no_68_by_70
#print axioms independence_138
end
end Erdos64
