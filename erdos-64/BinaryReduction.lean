import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push

/-!
# Erdős 64. A conditional binary reduction for cubic bipartite graphs

This is the suppression and binary-code argument of §6 of
https://hexagonmath.org/pdf/2612.01080v1 with two changes. We keep degree-one
vertices when both defects land together. We also add a linear term to the
pair-distance estimate so only the inverse columns are needed.

Graphs are finite relations. A cycle is a list indexed by `Fin n` with distinct
vertices, including the wraparound edge. A bipartite graph has two disjoint
tagged sides, so its cycles are given by two such lists traversed alternately.
The finite exclusions are hypotheses, never computed by Lean here.
The later sphere argument removes the need for a separate cubic exclusion.
-/

namespace Erdos64
open Finset
open scoped symmDiff Classical
noncomputable section
variable {A B : Type}

theorem sum_mono_nat {s : Finset A} {f g : A → ℕ}
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact Nat.add_le_add (h a (mem_insert_self a s))
      (ih fun i hi => h i (mem_insert_of_mem hi))

def succC {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, Nat.zero_lt_of_lt i.isLt⟩

private theorem double_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : succC (succC i) ≠ i := by
  unfold succC
  split <;> split <;> intro e <;> have := congrArg Fin.val e <;> dsimp at * <;> omega

def HasPowerCycle (s : Finset A) (E : A → A → Prop) : Prop :=
  ∃ (n k : ℕ), 4 ≤ n ∧ n = 2 ^ k ∧ ∃ x : Fin n → A,
    Function.Injective x ∧ ∀ i, x i ∈ s ∧ E (x i) (x (succC i))

/-- Here n is half the length, so n = 2 also excludes rectangles. -/
def HasBipartitePowerCycle (R : A → B → Prop) : Prop :=
  ∃ (n k : ℕ), 2 ≤ n ∧ n = 2 ^ k ∧ ∃ (x : Fin n → A) (y : Fin n → B),
    Function.Injective x ∧ Function.Injective y ∧
    ∀ i, R (x i) (y i) ∧ R (x (succC i)) (y i)

private theorem no_rectangle {R : A → B → Prop} (h : ¬ HasBipartitePowerCycle R)
    {a a' : A} {b b' : B} (ha : a ≠ a') (h₁ : R a b) (h₂ : R a' b)
    (h₃ : R a b') (h₄ : R a' b') : b = b' := by
  by_contra hb
  apply h
  refine ⟨2, 1, by decide, rfl, fun i => if i.val = 0 then a else a',
    fun i => if i.val = 0 then b else b', ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [ha, Ne.symm ha]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hb, Ne.symm hb]
  · intro i
    fin_cases i
    · exact ⟨h₁, h₂⟩
    · exact ⟨h₄, h₃⟩

def degree (s : Finset A) (E : A → A → Prop) (a : A) : ℕ := #(s.filter (E a))

/-- Total deficit d = 2 allows two degree-two vertices or one degree-one vertex.
The relation outside s is immaterial. No connectivity condition is imposed. -/
def Exclusion (d limit : ℕ) : Prop :=
  ∀ (A : Type) (s : Finset A) (E : A → A → Prop),
    s.Nonempty → #s % 2 = 0 → #s ≤ limit →
    (∀ a, ¬ E a a) → (∀ a b, E a b → E b a) →
    (∀ a ∈ s, degree s E a ≤ 3) →
    (∑ a ∈ s, degree s E a) + d = #s * 3 → HasPowerCycle s E

variable [Fintype B]

def row (R : A → B → Prop) (s : Finset A) (b : B) : Finset A := s.filter fun a => R a b

def col (R : A → B → Prop) (a : A) : Finset B := univ.filter (R a)

def syn (R : A → B → Prop) (s : Finset A) : Finset B :=
  univ.filter fun b => #(row R s b) % 2 = 1

private theorem totals (R : A → B → Prop) (s : Finset A)
    (hc : ∀ a, #(col R a) = 3) : ∑ b, #(row R s b) = #s * 3 := by
  simp only [row, card_filter]
  rw [sum_comm]
  apply sum_const_nat
  intro a _
  simpa only [col, card_filter] using hc a

private theorem odd_sum (R : A → B → Prop) (s : Finset A) :
    ∑ b, (if b ∈ syn R s then 1 else 0 : ℕ) = #(syn R s) := by
  simp [sum_boole]

private theorem parity (R : A → B → Prop) (s : Finset A)
    (hc : ∀ a, #(col R a) = 3) : #s % 2 = #(syn R s) % 2 := by
  have e : (∑ b, #(row R s b)) = 2 * (∑ b, #(row R s b) / 2) +
      ∑ b, (if b ∈ syn R s then 1 else 0 : ℕ) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    simp only [syn, mem_filter, mem_univ, true_and]
    split <;> omega
  rw [totals R s hc, odd_sum] at e
  omega

/- Addition over the binary field is symmetric difference. -/
private theorem diff_card (s t : Finset A) :
    #(s ∆ t) = #(s \ t) + #(t \ s) := by
  change #((s \ t) ∪ (t \ s)) = _
  apply card_union_of_disjoint
  exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1

theorem syn_add (R : A → B → Prop) (s t : Finset A) :
    syn R (s ∆ t) = syn R s ∆ syn R t := by
  ext b
  have hrow : row R (s ∆ t) b = row R s b ∆ row R t b := by
    ext a
    by_cases h : R a b <;> simp [row, mem_symmDiff, h]
  have h := card_sdiff_add_card_inter (row R s b) (row R t b)
  have ht := card_sdiff_add_card_inter (row R t b) (row R s b)
  rw [inter_comm] at ht
  simp only [syn, mem_symmDiff, mem_filter, mem_univ, true_and, hrow, diff_card]
  omega

private theorem syn_unit (R : A → B → Prop) (a : A) :
    syn R {a} = col R a := by
  ext b
  simp only [syn, col, row, mem_filter, mem_univ, true_and, card_filter, sum_singleton]
  by_cases h : R a b <;> simp [h]

omit [Fintype B] in
private theorem row_le (R : A → B → Prop) [Fintype A]
    (hr : ∀ b, #(row R univ b) = 3) (s : Finset A) (b : B) :
    #(row R s b) ≤ 3 := by
  rw [← hr b]
  exact card_le_card (filter_subset_filter _ (subset_univ s))

private theorem choose_trim (u : Finset A) (hu : #u ≤ 3) :
    ∃ t : Finset A, t ⊆ u ∧ (#t = 0 ∨ #t = 2) ∧
      #t + (if #u % 2 = 1 then 1 else 0 : ℕ) = #u := by
  by_cases he : #u % 2 = 1
  · obtain ⟨a, ha⟩ := card_pos.mp (show 0 < #u by omega)
    refine ⟨u.erase a, erase_subset a u, ?_, ?_⟩
    · rw [card_erase_of_mem ha]
      omega
    · rw [card_erase_of_mem ha, if_pos he]
      omega
  · exact ⟨u, Subset.rfl, by omega, by rw [if_neg he, Nat.add_zero]⟩

/-- A retained pair in any row is an edge on the support. -/
def link (t : B → Finset A) (a c : A) : Prop :=
  a ≠ c ∧ ∃ b, a ∈ t b ∧ c ∈ t b

private theorem two_members {u : Finset A} {x y : A}
    (h : #u = 0 ∨ #u = 2) (hx : x ∈ u) (hy : y ∈ u) (hne : x ≠ y) :
    u = {x,y} := by
  have hc := card_pos.mpr ⟨x,hx⟩
  symm
  apply eq_of_subset_of_card_le
  · intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hx
    · exact hy
  · rw [card_pair hne]
    omega

omit [Fintype B] in
private theorem lift_cycle {R : A → B → Prop} {s : Finset A} (t : B → Finset A)
    (ht : ∀ b, t b ⊆ row R s b) (hp : ∀ b, #(t b) = 0 ∨ #(t b) = 2)
    (h : HasPowerCycle s (link t)) : HasBipartitePowerCycle R := by
  obtain ⟨n,k,hn,he,x,hx,hl⟩ := h
  choose y hy using fun i => (hl i).2.2
  refine ⟨n,k,by omega,he,x,y,?_,?_,?_⟩
  · exact hx
  · intro i j hij
    have hi := two_members (hp (y i)) (hy i).1 (hy i).2 (hl i).2.1
    have hj := (hy j).1
    have hj' := (hy j).2
    rw [← hij, hi, mem_insert, mem_singleton] at hj hj'
    rcases hj with h₁ | h₁
    · exact (hx h₁).symm
    · have hji := hx h₁
      rcases hj' with h₂ | h₂
      · exact False.elim (double_ne (by omega) i (by rw [← hji, hx h₂]))
      · exact ((hl j).2.1 (h₁.trans h₂.symm)).elim
  · intro i
    exact ⟨(mem_filter.mp (ht _ (hy i).1)).2, (mem_filter.mp (ht _ (hy i).2)).2⟩

private theorem link_degree {R : A → B → Prop} {s : Finset A} (t : B → Finset A)
    (ht : ∀ b, t b ⊆ row R s b) (hp : ∀ b, #(t b) = 0 ∨ #(t b) = 2)
    (hfree : ¬ HasBipartitePowerCycle R) (a : A) :
    degree s (link t) a = #(univ.filter fun b => a ∈ t b) := by
  let N := s.filter (link t a)
  have hN (c : A) (hc : c ∈ N) : a ≠ c ∧ ∃ b, a ∈ t b ∧ c ∈ t b :=
    (mem_filter.mp hc).2
  choose f hf using fun c hc => (hN c hc).2
  refine card_bij f (fun c hc => mem_filter.mpr ⟨mem_univ _, (hf c hc).1⟩) ?_ ?_
  · intro c hc d hd hcd
    have e := two_members (hp _) (hf c hc).1 (hf c hc).2 (hN c hc).1
    have hd' := (hf d hd).2
    rw [← hcd, e, mem_insert, mem_singleton] at hd'
    exact (hd'.resolve_left (Ne.symm (hN d hd).1)).symm
  · intro b hb
    have ha := (mem_filter.mp hb).2
    have hpos := card_pos.mpr ⟨a,ha⟩
    have htwo := hp b
    have htail : 0 < #((t b).erase a) := by rw [card_erase_of_mem ha]; omega
    obtain ⟨c, hc⟩ := card_pos.mp htail
    obtain ⟨hne,hcb⟩ := mem_erase.mp hc
    have hcn : c ∈ N :=
      mem_filter.mpr ⟨(mem_filter.mp (ht b hcb)).1, hne.symm, b, ha, hcb⟩
    refine ⟨c, hcn, no_rectangle hfree hne.symm ?_ ?_ ?_ ?_⟩
    · exact (mem_filter.mp (ht _ (hf c hcn).1)).2
    · exact (mem_filter.mp (ht _ (hf c hcn).2)).2
    · exact (mem_filter.mp (ht _ ha)).2
    · exact (mem_filter.mp (ht _ hcb)).2

variable [Fintype A]

/-- The finite exclusion for deficit d rules out all small nonzero supports
of even order with d odd rows. The right-hand side needs only degree ≤ 3. -/
theorem suppression {R : A → B → Prop}
    (hc : ∀ a, #(col R a) = 3) (hr : ∀ b, #(row R univ b) ≤ 3)
    (hfree : ¬ HasBipartitePowerCycle R)
    {s : Finset A} (hs : s.Nonempty) {d limit : ℕ} (hk : #(syn R s) = d)
    (he : d % 2 = 0) (ex : Exclusion d limit) : limit < #s := by
  by_contra! hsmall
  have hr' (b : B) : #(row R s b) ≤ 3 :=
    (card_le_card (filter_subset_filter _ (subset_univ s))).trans (hr b)
  choose t ht hp hd using fun b => choose_trim (row R s b) (hr' b)
  apply hfree
  apply lift_cycle t ht hp
  apply ex A s (link t) hs (by rw [parity R s hc, hk, he]) hsmall
  · exact fun a h => h.1 rfl
  · rintro a c ⟨hne,b,ha,hc'⟩
    exact ⟨hne.symm,b,hc',ha⟩
  · intro a _
    rw [link_degree t ht hp hfree, ← hc a]
    apply card_le_card
    intro b hb
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (ht _ (mem_filter.mp hb).2)).2⟩
  · have e : ∑ a ∈ s, degree s (link t) a = ∑ b, #(t b) := by
      simp only [link_degree t ht hp hfree, card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [← card_filter]
      congr 1
      ext a
      exact mem_filter.trans
        ⟨fun h => h.2, fun h => ⟨(mem_filter.mp (ht b h)).1, h⟩⟩
    rw [e, ← hk, ← odd_sum, ← sum_add_distrib, ← totals R s hc]
    apply sum_congr rfl
    intro b _
    simpa only [syn, mem_filter, mem_univ, true_and] using hd b

#print axioms suppression

/-- A nonzero kernel vector has support of size at most two thirds of
the number of rows, by counting its incidences. -/
theorem kernel_bound {R : A → B → Prop}
    (hc : ∀ a, #(col R a) = 3) (hr : ∀ b, #(row R univ b) = 3)
    {s : Finset A} (hs : syn R s = ∅) :
    #s * 3 ≤ Fintype.card B * 2 := by
  have h (b : B) : #(row R s b) ≤ 2 := by
    have h1 := row_le R hr s b
    have h2 : b ∉ syn R s := by simp [hs]
    simp only [syn, mem_filter, mem_univ, true_and] at h2
    omega
  rw [← totals R s hc]
  have e := sum_mono_nat (s := (univ : Finset B)) (g := fun _ => 2) (fun b _ => h b)
  rw [sum_const_nat (m := 2) (fun _ _ => rfl), card_univ] at e
  exact e

private theorem pair_bound {R : A → B → Prop}
    (hc : ∀ a, #(col R a) = 3) (hr : ∀ b, #(row R univ b) ≤ 3)
    (hfree : ¬ HasBipartitePowerCycle R)
    {t : ℕ} (he : t % 2 = 0) (ex : Exclusion 2 (t-2))
    {s : Finset A} (hs : #(syn R s) = 2) : t ≤ #s := by
  have hpos : s.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hs
    simp [syn, row] at hs
  have hp := parity R s hc
  have hb := suppression hc hr hfree hpos hs (by decide) ex
  omega

private theorem unit_bound {R : A → B → Prop}
    (hc : ∀ a, #(col R a) = 3) (hr : ∀ b, #(row R univ b) ≤ 3)
    (hfree : ¬ HasBipartitePowerCycle R)
    {t : ℕ} (he : t % 2 = 0) (ex : Exclusion 2 (t-2))
    {s : Finset A} {i : B} (hs : syn R s = {i}) : t + 1 ≤ #s := by
  have hi : i ∈ syn R s := by simp [hs]
  have ho := (mem_filter.mp hi).2
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < #(row R s i) by omega)
  obtain ⟨has, hai⟩ := mem_filter.mp ha
  have hic : i ∈ col R a := mem_filter.mpr ⟨mem_univ _, hai⟩
  have hd : s ∆ {a} = s.erase a := by
    ext x
    by_cases e : x = a <;> simp [mem_symmDiff, e, has, and_comm]
  have h2 : #(syn R (s ∆ {a})) = 2 := by
    rw [syn_add, hs, syn_unit]
    have hd' : ({i} : Finset B) ∆ col R a = (col R a).erase i := by
      ext x
      by_cases e : x = i <;> simp [mem_symmDiff, e, hic, and_comm]
    rw [hd', card_erase_of_mem hic, hc]
  have hb := pair_bound hc hr hfree he ex h2
  rw [hd, card_erase_of_mem has] at hb
  have hspos := card_pos.mpr ⟨a,has⟩
  omega

#print axioms kernel_bound

def bit (f : B → Finset A) (a : A) (i : B) : ℕ := if a ∈ f i then 1 else 0
def gap (f : B → Finset A) (a : A) (i : B) : ℕ := if a ∈ f i then 0 else 1

private theorem bits (f : B → Finset A) :
    (∑ i, #(f i)) = ∑ a, ∑ i, bit f a i := by
  rw [sum_comm (s := (univ : Finset A))]
  apply sum_congr rfl
  intro i _
  have h : f i = univ.filter (fun a => a ∈ f i) := by ext; simp
  exact (congrArg Finset.card h).trans (card_filter _ _)

private theorem directed (f : B → Finset A) :
    (∑ i, ∑ j, #(f i \ f j)) = ∑ a, (∑ i, bit f a i) * (∑ j, gap f a j) := by
  have hd (i j : B) : #(f i \ f j) = ∑ a, bit f a i * gap f a j := by
    have h : f i \ f j = univ.filter (fun a => a ∈ f i ∧ a ∉ f j) := by ext; simp
    rw [h, card_filter]
    apply sum_congr rfl
    intro a _
    by_cases hi : a ∈ f i <;> by_cases hj : a ∈ f j <;> simp [bit, gap, hi, hj]
  simp only [hd, sum_mul, mul_sum]
  rw [sum_comm_cycle]
  apply sum_congr rfl
  intro a _
  exact sum_comm (f := fun i j => bit f a i * gap f a j)

theorem pair_sum (f : B → Finset A) :
    (∑ i, ∑ j, #(f i ∆ f j)) = 2 * ∑ a, (∑ i, bit f a i) * (∑ j, gap f a j) := by
  rw [← directed, two_mul]
  simp only [diff_card, sum_add_distrib]
  exact congrArg (_ + ·) sum_comm

/-- The linear term accounts for the weight of each inverse column.
Equivalently, append a zero word and count distances over all m+1 words. -/
private theorem quadratic (x y m t : ℕ) (h : x + y = m) (hm : m < 2 * t) :
    2 * (x * y) + 2 * x ≤ (m + 1) * t := by
  have h1 : 4 * (x * (y+1)) ≤ (x+(y+1))^2 := by
    rcases Nat.le_total x (y+1) with e | e
    · obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le e
      rw [hz]
      nlinarith [Nat.zero_le (z*z)]
    · obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le e
      rw [hz]
      nlinarith [Nat.zero_le (z*z)]
  have h2 := Nat.mul_le_mul_left (m+1) (show m+1 ≤ 2*t by omega)
  rw [← Nat.add_assoc, h] at h1
  nlinarith

private theorem distance_upper (f : B → Finset A) {t : ℕ} (hm : Fintype.card B < 2*t) :
    (∑ i, ∑ j, #(f i ∆ f j)) + 2 * (∑ i, #(f i)) ≤
      Fintype.card A * ((Fintype.card B + 1) * t) := by
  rw [pair_sum, bits, mul_sum, mul_sum, ← sum_add_distrib]
  have h (a : A) : (∑ i, bit f a i) + (∑ j, gap f a j) = Fintype.card B := by
    rw [← sum_add_distrib, sum_const_nat (m := 1), card_univ, Nat.mul_one]
    intro i _
    by_cases hi : a ∈ f i <;> simp [bit, gap, hi]
  have e := sum_mono_nat (s := (univ : Finset A))
    (fun a _ => quadratic _ _ _ _ (h a) hm)
  rw [sum_const_nat (m := (Fintype.card B + 1) * t) (fun _ _ => rfl), card_univ] at e
  exact e

/-- Pairwise distance t and weight strictly above t force m ≥ 2t for a
binary code of m words of length m. -/
theorem plotkin (f : B → Finset A) (heq : Fintype.card A = Fintype.card B)
    (hpos : 0 < Fintype.card B) {t : ℕ} (hw : ∀ i, t+1 ≤ #(f i))
    (hd : ∀ i j, i ≠ j → t ≤ #(f i ∆ f j)) : 2*t ≤ Fintype.card B := by
  by_contra! hm
  have hu := distance_upper f hm
  rw [heq] at hu
  have hw' := sum_mono_nat (s := (univ : Finset B)) (fun i _ => hw i)
  rw [sum_const_nat (m := t+1) (fun _ _ => rfl), card_univ] at hw'
  have he (i : B) :
      Fintype.card B * t ≤ (∑ j, #(f i ∆ f j)) + t := by
    have h (j : B) : t ≤ #(f i ∆ f j) + if j = i then t else 0 := by
      by_cases e : j = i
      · rw [if_pos e]
        omega
      · rw [if_neg e, Nat.add_zero]
        exact hd i j (Ne.symm e)
    have e := sum_mono_nat (s := (univ : Finset B)) (fun j _ => h j)
    rw [sum_const_nat (m := t) (fun _ _ => rfl), card_univ, sum_add_distrib] at e
    simpa using e
  have hlow := sum_mono_nat (s := (univ : Finset B)) (fun i _ => he i)
  rw [sum_const_nat (m := Fintype.card B * t) (fun _ _ => rfl), card_univ,
    sum_add_distrib, sum_const_nat (m := t) (fun _ _ => rfl), card_univ] at hlow
  nlinarith

/-- For any even t, the two finite graph exclusions imply order at least 4t.
The cubic exclusion threshold L only needs 4t ≤ 3L + 4. -/
theorem binary_reduction {t L : ℕ} (he : t % 2 = 0) (hL : 4*t ≤ 3*L+4)
    (ex0 : Exclusion 0 L) (ex2 : Exclusion 2 (t-2))
    (R : A → B → Prop) (hne : 0 < Fintype.card A + Fintype.card B)
    (hc : ∀ a, #(col R a) = 3) (hr : ∀ b, #(row R univ b) = 3)
    (hfree : ¬ HasBipartitePowerCycle R) :
    4*t ≤ Fintype.card A + Fintype.card B := by
  have heq : Fintype.card A = Fintype.card B := by
    have h := totals R univ hc
    rw [sum_const_nat (m := 3) (fun b _ => hr b), card_univ, card_univ] at h
    omega
  by_contra! hsmall
  have hinj : Function.Injective (syn R) := by
    intro s u hsu
    by_contra hne'
    have hz : syn R (s ∆ u) = ∅ := by rw [syn_add, hsu, symmDiff_eq_empty.mpr rfl]
    have h1 := kernel_bound hc hr hz
    have h2 := suppression hc (fun b => (hr b).le) hfree (symmDiff_nonempty.mpr hne')
      (show #(syn R (s ∆ u)) = 0 by rw [hz, card_empty]) (by decide) ex0
    omega
  have hb := (Fintype.bijective_iff_injective_and_card (syn R)).mpr
    ⟨hinj, by rw [Fintype.card_finset, Fintype.card_finset, heq]⟩
  choose f hf using fun i : B => hb.2 {i}
  have hw := fun i => unit_bound hc (fun b => (hr b).le) hfree he ex2 (hf i)
  have hd (i j : B) (hij : i ≠ j) : t ≤ #(f i ∆ f j) := by
    apply pair_bound hc (fun b => (hr b).le) hfree he ex2
    rw [syn_add, hf, hf]
    have h : ({i} : Finset B) ∆ {j} = {i,j} := by
      ext x
      by_cases hi : x = i
      · simp [hi, mem_symmDiff, hij]
      · simp [hi, mem_symmDiff]
    rw [h, card_pair hij]
  have hl := plotkin f heq (by omega) hw hd
  omega

/-- Conditional 136-vertex lower bound for a nonempty cubic bipartite
counterexample. Both finite exclusions are external hypotheses. -/
theorem cubic_bipartite_136 (ex0 : Exclusion 0 44) (ex2 : Exclusion 2 32)
    (R : A → B → Prop) (hne : 0 < Fintype.card A + Fintype.card B)
    (hc : ∀ a, #(col R a) = 3) (hr : ∀ b, #(row R univ b) = 3)
    (hfree : ¬ HasBipartitePowerCycle R) :
    136 ≤ Fintype.card A + Fintype.card B :=
  binary_reduction (t := 34) (by decide) (by decide) ex0 ex2 R hne hc hr hfree

#print axioms plotkin
#print axioms binary_reduction
#print axioms cubic_bipartite_136

end
end Erdos64

namespace Erdos64
open Finset
open scoped symmDiff Classical
noncomputable section
variable {A B : Type}

/-- Deleting any edge gives two defects and preserves the order. -/
theorem erase_edge {L : ℕ} (ex : Exclusion 2 L) : Exclusion 0 L := by
  intro A s E hs he hl hi hsym hd hsum
  have hx : ∃ x ∈ s, 0 < degree s E x := by
    by_contra! h
    rw [sum_const_nat (m := 0) (fun a ha => Nat.eq_zero_of_le_zero (h a ha))] at hsum
    have := card_pos.mpr hs
    omega
  obtain ⟨x,hx,hpos⟩ := hx
  obtain ⟨y,hy⟩ := card_pos.mp hpos
  obtain ⟨hy,hxy⟩ := mem_filter.mp hy
  have hne : x ≠ y := fun e => hi x (by rw [← e] at hxy; exact hxy)
  let F (a b : A) := E a b ∧ ¬ (a = x ∧ b = y ∨ a = y ∧ b = x)
  have hdeg (a : A) :
      degree s F a + (if a = x then 1 else 0) + (if a = y then 1 else 0) = degree s E a := by
    unfold degree
    by_cases hax : a = x
    · subst a
      have h : @Finset.filter A (F x) (fun _ => Classical.propDecidable _) s = (s.filter (E x)).erase y := by
        ext b
        simp [F, hne, and_left_comm, and_comm, and_assoc]
      have h' : y ∈ s.filter (E x) := mem_filter.mpr ⟨hy,hxy⟩
      rw [h, card_erase_of_mem h', if_pos rfl, if_neg hne]
      have := card_pos.mpr ⟨y,h'⟩
      omega
    by_cases hay : a = y
    · subst a
      have h : @Finset.filter A (F y) (fun _ => Classical.propDecidable _) s = (s.filter (E y)).erase x := by
        ext b
        simp [F, Ne.symm hne, and_left_comm, and_comm, and_assoc]
      have h' : x ∈ s.filter (E y) := mem_filter.mpr ⟨hx,hsym _ _ hxy⟩
      rw [h, card_erase_of_mem h', if_pos rfl, if_neg hax]
      have := card_pos.mpr ⟨x,h'⟩
      omega
    · simp [F, hax, hay]
  have hf : HasPowerCycle s F := by
    apply ex A s F hs he hl
    · exact fun a h => hi a h.1
    · intro a b h
      refine ⟨hsym _ _ h.1, ?_⟩
      rintro (⟨hb,ha⟩ | ⟨hb,ha⟩)
      · exact h.2 (.inr ⟨ha,hb⟩)
      · exact h.2 (.inl ⟨ha,hb⟩)
    · intro a ha
      have := hd a ha
      have := hdeg a
      omega
    · have e := sum_congr (s₁ := s) rfl (fun a _ => hdeg a)
      rw [sum_add_distrib, sum_add_distrib] at e
      simp only [sum_ite_eq', if_pos hx, if_pos hy] at e
      rw [Nat.add_zero] at hsum
      rw [← hsum, ← e]
  obtain ⟨n,k,hn,hk,f,hf,hc⟩ := hf
  exact ⟨n,k,hn,hk,f,hf,fun i => ⟨(hc i).1,(hc i).2.1⟩⟩

variable [Fintype A] [Fintype B]

theorem small_syndrome {t : ℕ} (he : t % 2 = 0) {R : A → B → Prop}
    (hc : ∀ a, #(col R a) = 3) (hr : ∀ b, #(row R univ b) ≤ 3)
    (hfree : ¬ HasBipartitePowerCycle R)
    (ex : Exclusion 2 (t-2)) {s : Finset A} (hs : s.Nonempty)
    (hb : #(syn R s) ≤ 2) : t ≤ #s := by
  have hp := parity R s hc
  by_cases h : #(syn R s) = 0
  · have := suppression hc hr hfree hs h (by decide) (erase_edge ex)
    omega
  by_cases h' : #(syn R s) = 1
  · obtain ⟨i,hi⟩ := card_eq_one.mp h'
    exact (Nat.le_succ _).trans (unit_bound (t := t) hc hr hfree he ex hi)
  · exact pair_bound (t := t) hc hr hfree he ex (by omega)

omit [Fintype A] in
private theorem total_eq {s : Finset A} {f g : A → ℕ}
    (h : ∀ a ∈ s, f a ≤ g a) (e : ∑ a ∈ s, f a = ∑ a ∈ s, g a) (a : A) (ha : a ∈ s) :
    f a = g a := by
  have h' := sum_mono_nat (s := s.erase a) (f := f) (g := g)
    (fun i hi => h i (mem_of_mem_erase hi))
  rw [← add_sum_erase s f ha, ← add_sum_erase s g ha] at e
  have := h a ha
  omega

theorem sphere_upper (f : B → Finset A) :
    2 * (∑ i, ∑ j, #(f i ∆ f j)) ≤
      Fintype.card A * (Fintype.card B ^ 2) := by
  rw [pair_sum, mul_sum, mul_sum]
  have h (a : A) : (∑ i, bit f a i) + (∑ j, gap f a j) = Fintype.card B := by
    rw [← sum_add_distrib, sum_const_nat (m := 1), card_univ, Nat.mul_one]
    intro i _
    by_cases hi : a ∈ f i <;> simp [bit, gap, hi]
  have hquad (x y : ℕ) : 2*(2*(x*y)) ≤ (x+y)^2 := by
    rcases Nat.le_total x y with e | e
    · obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le e
      rw [hz]
      nlinarith [Nat.zero_le (z*z)]
    · obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le e
      rw [hz]
      nlinarith [Nat.zero_le (z*z)]
  have e := sum_mono_nat (s := (univ : Finset A))
    (fun a _ => hquad (∑ i, bit f a i) (∑ j, gap f a j))
  simp only [h] at e
  rw [sum_const_nat (m := Fintype.card B ^ 2) (fun _ _ => rfl), card_univ] at e
  exact e

private theorem counts (m q D t : ℕ) (hpos : 0 < m) (hm : m < 2*t) (hq : m+1 ≤ q)
    (hu : 2*D ≤ m*(q^2)) (hl : q*(q*t) ≤ D + q*t) :
    m+1 = 2*t ∧ q = 2*t ∧ q*(q*t) = D + q*t := by
  have h : q * (2*t*q) ≤ q * (m*q+2*t) := by linarith only [hu, hl]
  have h' := Nat.le_of_mul_le_mul_left h (show 0 < q by omega)
  have hm' : m+1 = 2*t := by
    by_contra hne
    have hlt : m+2 ≤ 2*t := by omega
    have hmul := Nat.mul_le_mul_right m hlt
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hq
    have hgap := Nat.mul_le_mul_right z hm.le
    rw [hz] at h'
    linarith only [hpos,h',hmul,hgap]
  have hq' : q = 2*t := by
    linarith only [h',hq,hm',congrArg (fun n => n*q) hm']
  refine ⟨hm',hq',?_⟩
  linarith only [hu,hl,congrArg (fun n => n*q^2) hm',congrArg (fun n => n*q) hq']

private theorem sphere_tight {t : ℕ} (f : B → Finset A)
    (hpos : 0 < Fintype.card A) (hm : Fintype.card A < 2*t)
    (hq : Fintype.card A + 1 ≤ Fintype.card B)
    (hd : ∀ i j, i ≠ j → t ≤ #(f i ∆ f j)) :
    Fintype.card A + 1 = 2*t ∧ Fintype.card B = 2*t ∧
    ∀ i j, i ≠ j → #(f i ∆ f j) = t := by
  let g (i j : B) := #(f i ∆ f j) + if j = i then t else 0
  have h (i j : B) : t ≤ g i j := by
    by_cases e : j = i
    · simp [g,e]
    · simpa [g,e] using hd i j (Ne.symm e)
  have hrow (i : B) : ∑ _j : B, (t : ℕ) ≤ ∑ j, g i j :=
    sum_mono_nat (fun j _ => h i j)
  have hlow := sum_mono_nat (s := (univ : Finset B)) (fun i _ => hrow i)
  have hleft : (∑ _i : B, ∑ _j : B, (t : ℕ)) = Fintype.card B * (Fintype.card B * t) := by
    rw [sum_const_nat (m := Fintype.card B * t), card_univ]
    intro i _
    rw [sum_const_nat (m := t) (fun _ _ => rfl), card_univ]
  have hright : (∑ i, ∑ j, g i j) = (∑ i, ∑ j, #(f i ∆ f j)) + Fintype.card B * t := by
    simp only [g, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    rw [sum_const_nat (m := t) (fun _ _ => rfl), card_univ]
  rw [hleft, hright] at hlow
  obtain ⟨hm',hq',e⟩ := counts _ _ _ t hpos hm hq (sphere_upper f) hlow
  rw [← hleft, ← hright] at e
  refine ⟨hm',hq',?_⟩
  intro i j hij
  have er := total_eq (fun i _ => hrow i) e i (mem_univ i)
  have ec := total_eq (fun j _ => h i j) er j (mem_univ j)
  simpa [g, Ne.symm hij] using ec.symm

omit [Fintype A] in
private theorem cancel_diff (x y z : Finset A) :
    (x ∆ z) ∆ (y ∆ z) = x ∆ y := by
  ext a
  by_cases hx : a ∈ x <;> by_cases hy : a ∈ y <;> by_cases hz : a ∈ z <;>
    simp [mem_symmDiff,hx,hy,hz]

omit [Fintype A] in
theorem diff_close {x y z : Finset A} (hx : #(x ∆ z) ≤ 1) (hy : #(y ∆ z) ≤ 1) :
    #(x ∆ y) ≤ 2 := by
  rw [← cancel_diff x y z, diff_card]
  have h1 := card_sdiff_add_card_inter (x ∆ z) (y ∆ z)
  have h2 := card_sdiff_add_card_inter (y ∆ z) (x ∆ z)
  omega

def sphere (R : A → B → Prop) (y : Finset B) : Finset (Finset A) :=
  univ.filter fun s => #(syn R s ∆ y) ≤ 1

private theorem cap {t : ℕ} (he : t % 2 = 0) (R : A → B → Prop)
    (hc : ∀ a, #(col R a) = 3) (hr : ∀ b, #(row R univ b) = 3)
    (hfree : ¬ HasBipartitePowerCycle R) (ex : Exclusion 2 (t-2))
    (hpos : 0 < Fintype.card A) (hm : Fintype.card A < 2*t) (y : Finset B)
    (hq : Fintype.card A + 1 ≤ #(sphere R y)) :
    Fintype.card A + 1 = 2*t ∧ #(sphere R y) = 2*t ∧
    ∀ i ∈ sphere R y, ∀ j ∈ sphere R y, i ≠ j → #(i ∆ j) = t := by
  have hd (i j : ↥(sphere R y)) (hne : i ≠ j) : t ≤ #(i.val ∆ j.val) := by
    apply small_syndrome he hc (fun b => (hr b).le) hfree ex
    · exact symmDiff_nonempty.mpr (fun e => hne (Subtype.ext e))
    · rw [syn_add]
      exact diff_close (mem_filter.mp i.property).2 (mem_filter.mp j.property).2
  have hq' : Fintype.card A + 1 ≤ Fintype.card ↥(sphere R y) := by simpa using hq
  obtain ⟨ha, hb, hd'⟩ := sphere_tight (fun i : ↥(sphere R y) => i.val) hpos hm hq' hd
  refine ⟨ha, by simpa using hb, ?_⟩
  intro i hi j hj hne
  exact hd' ⟨i,hi⟩ ⟨j,hj⟩ (fun e => hne (congrArg Subtype.val e))

private theorem neighbours (x : Finset B) :
    #(univ.filter fun y : Finset B => #(x ∆ y) ≤ 1) = Fintype.card B + 1 := by
  let U := (univ : Finset B).image (fun b => ({b} : Finset B))
  have hu : ∅ ∉ U := by simp [U]
  have hsize : #(insert ∅ U) = Fintype.card B + 1 := by
    rw [card_insert_of_not_mem hu]
    unfold U
    rw [card_image_of_injective, card_univ]
    intro a b e
    simpa using e
  have hmem (z : Finset B) : z ∈ insert ∅ U ↔ #z ≤ 1 := by
    constructor
    · intro h
      rcases mem_insert.mp h with he | hi
      · simp [he]
      · obtain ⟨b,_,hb⟩ := mem_image.mp hi
        rw [← hb, card_singleton]
    · intro h
      by_cases hz : z = ∅
      · exact mem_insert.mpr (.inl hz)
      · have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
        obtain ⟨b,rfl⟩ := card_eq_one.mp (show #z = 1 by omega)
        exact mem_insert.mpr (.inr (mem_image.mpr ⟨b,mem_univ _,rfl⟩))
  have hinv (z : Finset B) : x ∆ (x ∆ z) = z := by
    ext b
    by_cases hx : b ∈ x <;> by_cases hz : b ∈ z <;> simp [mem_symmDiff,hx,hz]
  rw [← hsize]
  refine card_bij (fun y _ => x ∆ y) (fun y hy => (hmem _).mpr (mem_filter.mp hy).2) ?_ ?_
  · intro i _ j _ e
    simpa only [hinv] using congrArg (fun z => x ∆ z) e
  · intro z hz
    refine ⟨x ∆ z,mem_filter.mpr ⟨mem_univ _,?_⟩,hinv z⟩
    rw [hinv]
    exact (hmem _).mp hz

theorem sphere_total (R : A → B → Prop) :
    (∑ y, #(sphere R y)) = Fintype.card (Finset A) * (Fintype.card B + 1) := by
  simp only [sphere,card_filter]
  rw [sum_comm, sum_const_nat (m := Fintype.card B + 1), card_univ]
  intro s _
  rw [← card_filter]
  exact neighbours (syn R s)

/-- The syndrome map need not be injective. For each y collect all supports
whose syndrome is within distance one of y. Their average number is m+1.
The distance bound forces equality everywhere when m < 2*t. -/
theorem sphere_alternative {t : ℕ} (he : t % 2 = 0)
    (ex : Exclusion 2 (t-2))
    (R : A → B → Prop) (hne : 0 < Fintype.card A + Fintype.card B)
    (hc : ∀ a, #(col R a) = 3) (hr : ∀ b, #(row R univ b) = 3)
    (hfree : ¬ HasBipartitePowerCycle R) :
    4*t ≤ Fintype.card A + Fintype.card B ∨
      (Fintype.card A + Fintype.card B + 2 = 4*t ∧
        2*t ∣ 2^(2*t-1) ∧ ¬ Exclusion 0 t) := by
  have heq : Fintype.card A = Fintype.card B := by
    have h := totals R univ hc
    rw [sum_const_nat (m := 3) (fun b _ => hr b), card_univ, card_univ] at h
    omega
  by_cases h : 4*t ≤ Fintype.card A + Fintype.card B
  · exact Or.inl h
  have hsmall := Nat.lt_of_not_ge h
  right
  have hpos : 0 < Fintype.card A := by omega
  have ha : Fintype.card A < 2*t := by omega
  have hub (y : Finset B) : #(sphere R y) ≤ Fintype.card A + 1 := by
    by_contra! h
    obtain ⟨h₁,h₂,_⟩ := cap he R hc hr hfree ex hpos ha y h.le
    omega
  have htotal : ∑ y, #(sphere R y) = ∑ _y : Finset B, (Fintype.card A + 1) := by
    rw [sphere_total, sum_const_nat (m := Fintype.card A + 1) (fun _ _ => rfl), card_univ,
      Fintype.card_finset, Fintype.card_finset, heq]
  have hs (y : Finset B) : #(sphere R y) = Fintype.card A + 1 :=
    total_eq (fun y _ => hub y) htotal y (mem_univ y)
  have hcap := fun y => cap he R hc hr hfree ex hpos ha y (hs y).ge
  have hm := (hcap ∅).1
  -- In the equality case every attained center y has exactly 2*t preimages.
  -- A distance-one syndrome shift would force odd distance, contradicting t.
  let pre (y : Finset B) := univ.filter (fun x => syn R x = y)
  have hpre (y : Finset B) (hp : (pre y).Nonempty) : #(pre y) = 2*t := by
    obtain ⟨u,hu⟩ := hp
    have hu' : syn R u = y := (mem_filter.mp hu).2
    have hsub : pre y ⊆ sphere R y := by
      intro x hx
      have h : syn R x = y := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _, by rw [h, symmDiff_eq_empty.mpr rfl, card_empty]; decide⟩
    have e : pre y = sphere R y := by
      apply Subset.antisymm hsub
      intro x hx
      by_cases hxu : x = u
      · exact hxu.symm ▸ hu
      have hd := (hcap y).2.2 x hx u (hsub hu) hxu
      have hpar := parity R (x ∆ u) hc
      rw [hd, syn_add, hu'] at hpar
      have hb : #(syn R x ∆ y) ≤ 1 := (mem_filter.mp hx).2
      have hz : #(syn R x ∆ y) = 0 := by omega
      exact mem_filter.mpr ⟨mem_univ _, symmDiff_eq_empty.mp (card_eq_zero.mp hz)⟩
    rw [e, (hcap y).2.1]
  have hcount : ∑ y, #(pre y) = Fintype.card (Finset A) := by
    simp only [pre, card_filter]
    rw [sum_comm, sum_const_nat (m := 1), card_univ, Nat.mul_one]
    intro x _
    simp
  let imageSet := univ.filter (fun y => (pre y).Nonempty)
  have hsum : (∑ y ∈ imageSet, #(pre y)) = ∑ y, #(pre y) := by
    unfold imageSet
    rw [sum_filter]
    apply sum_congr rfl
    intro y _
    by_cases hp : (pre y).Nonempty
    · rw [if_pos hp]
    · rw [if_neg hp, not_nonempty_iff_eq_empty.mp hp, card_empty]
  have hm' : Fintype.card A = 2*t-1 := by omega
  rw [sum_const_nat (m := 2*t) (fun y hy => hpre y (mem_filter.mp hy).2),
      hcount, Fintype.card_finset, hm'] at hsum
  refine ⟨by omega, ⟨#imageSet, hsum.symm.trans (Nat.mul_comm _ _)⟩, ?_⟩
  -- In particular the zero fibre has at least two elements. Their
  -- symmetric difference suppresses to a power-free cubic graph on t vertices.
  intro ex0
  let z := syn R ∅
  have hn : (pre z).Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < #(pre z) by rw [hpre z hn]; omega)
  have hz (u : Finset A) (hu : u ∈ pre z) : u ∈ sphere R z := by
    have e : syn R u = z := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_univ _, by rw [e, symmDiff_eq_empty.mpr rfl, card_empty]; decide⟩
  have hd := (hcap z).2.2 x (hz x hx) y (hz y hy) hxy
  have hzero : #(syn R (x ∆ y)) = 0 := by
    rw [syn_add, show syn R x = z from (mem_filter.mp hx).2,
      show syn R y = z from (mem_filter.mp hy).2, symmDiff_eq_empty.mpr rfl, card_empty]
  exact (Nat.not_lt_of_ge hd.le) (suppression hc (fun b => (hr b).le)
    hfree (symmDiff_nonempty.mpr hxy) hzero (by decide) ex0)

theorem sphere_bound {t : ℕ} (he : t % 2 = 0)
    (hdiv : ¬ (2*t ∣ 2^(2*t-1))) (ex : Exclusion 2 (t-2))
    (R : A → B → Prop) (hne : 0 < Fintype.card A + Fintype.card B)
    (hc : ∀ a, #(col R a) = 3) (hr : ∀ b, #(row R univ b) = 3)
    (hfree : ¬ HasBipartitePowerCycle R) :
    4*t ≤ Fintype.card A + Fintype.card B := by
  exact (sphere_alternative he ex R hne hc hr hfree).resolve_right (fun h => hdiv h.2.1)

/-- The special case t = 34 requires only the even two-deficit exclusion. -/
theorem sphere_reduction (ex : Exclusion 2 32)
    (R : A → B → Prop) (hne : 0 < Fintype.card A + Fintype.card B)
    (hc : ∀ a, #(col R a) = 3) (hr : ∀ b, #(row R univ b) = 3)
    (hfree : ¬ HasBipartitePowerCycle R) :
    136 ≤ Fintype.card A + Fintype.card B :=
  sphere_bound (t := 34) (by decide) (by decide) ex R hne hc hr hfree

#print axioms erase_edge
#print axioms sphere_alternative
#print axioms sphere_bound
#print axioms sphere_reduction

end
end Erdos64

/-! ## Ordinary graph formulation -/

namespace Erdos64
open Finset
open scoped Classical
noncomputable section
variable {A B V : Type}

private def half {n : ℕ} (i : Fin (2*n)) : Fin n := ⟨i.val / 2, by omega⟩

private theorem next_even {n : ℕ} (i : Fin (2*n)) (h : i.val % 2 = 0) :
    (succC i).val % 2 = 1 ∧ half (succC i) = half i := by
  constructor
  · unfold succC
    split <;> dsimp <;> omega
  · apply Fin.ext
    unfold half succC
    split <;> dsimp <;> omega

private theorem next_odd {n : ℕ} (i : Fin (2*n)) (h : i.val % 2 ≠ 0) :
    (succC i).val % 2 = 0 ∧ half (succC i) = succC (half i) := by
  constructor
  · unfold succC
    split <;> dsimp
    omega
  · apply Fin.ext
    change (succC i).val / 2 = (succC (half i)).val
    unfold succC
    by_cases he : i.val+1 < 2*n
    · have he' : (half i).val+1 < n := by change i.val/2 + 1 < n; omega
      rw [dif_pos he,dif_pos he']
      change (i.val+1)/2 = i.val/2+1
      omega
    · have he' : ¬ (half i).val+1 < n := by change ¬ i.val/2 + 1 < n; omega
      rw [dif_neg he,dif_neg he']
      change (0 : ℕ)/2 = 0
      decide

/-- Interleaving the two injections yields a simple ordinary cycle including
the wraparound edge. Edges between nonconsecutive vertices are allowed. -/
theorem interleave [Fintype V] {R : A → B → Prop} {E : V → V → Prop}
    (f : A → V) (g : B → V) (hf : Function.Injective f) (hg : Function.Injective g)
    (hdis : ∀ a b, f a ≠ g b) (hs : ∀ a b, E a b → E b a)
    (hr : ∀ a b, R a b → E (f a) (g b)) (h : HasBipartitePowerCycle R) :
    HasPowerCycle univ E := by
  obtain ⟨n,k,hn,hk,x,y,hx,hy,hedge⟩ := h
  let z (i : Fin (2*n)) :=
    if i.val % 2 = 0 then f (x (half i)) else g (y (half i))
  refine ⟨2*n,k+1,by omega,by rw [pow_succ,← hk,Nat.mul_comm],z,?_,?_⟩
  · intro i j e
    unfold z at e
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
    · rw [if_pos hi,if_pos hj] at e
      have h := congrArg Fin.val (hx (hf e))
      simp only [half] at h
      omega
    · rw [if_pos hi,if_neg hj] at e
      exact (hdis _ _ e).elim
    · rw [if_neg hi,if_pos hj] at e
      exact (hdis _ _ e.symm).elim
    · rw [if_neg hi,if_neg hj] at e
      have h := congrArg Fin.val (hy (hg e))
      simp only [half] at h
      omega
  · intro i
    refine ⟨mem_univ _, ?_⟩
    unfold z
    by_cases hi : i.val % 2 = 0
    · obtain ⟨ho, hp⟩ := next_even i hi
      rw [if_pos hi, if_neg (show (succC i).val % 2 ≠ 0 by omega), hp]
      exact hr _ _ (hedge _).1
    · obtain ⟨he, hp⟩ := next_odd i hi
      rw [if_neg hi, if_pos he, hp]
      exact hs _ _ (hr _ _ (hedge _).2)

/-- A two-colouring. Every edge has its endpoints in opposite colour classes.
This also excludes self-loops. -/
def Bipartite (E : V → V → Prop) : Prop :=
  ∃ p : V → Prop, ∀ x y, E x y → (p x ↔ ¬p y)

variable [Fintype V]
def side (p : V → Prop) : Finset V := univ.filter p

theorem side_mem {p : V → Prop} (a : ↥(side p)) : p a.val :=
  (mem_filter.mp a.property).2

theorem side_size (p : V → Prop) :
    Fintype.card ↥(side p) + Fintype.card ↥(side (fun v => ¬p v)) = Fintype.card V := by
  simp only [Fintype.card_coe, side, card_filter]
  rw [← sum_add_distrib, sum_const_nat (m := 1), card_univ, Nat.mul_one]
  intro a _
  by_cases h : p a <;> simp [h]

theorem side_degree_le (p : V → Prop) (E : V → V → Prop) (v : V) :
    #(univ.filter (fun a : ↥(side p) => E v a.val)) ≤ degree univ E v := by
  exact card_le_card_of_injOn Subtype.val
    (fun a ha => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩)
    (fun _ _ _ _ e => Subtype.ext e)

theorem side_degree (p : V → Prop) (E : V → V → Prop) (v : V)
    (h : ∀ w, E v w → p w) :
    #(univ.filter (fun a : ↥(side p) => E v a.val)) = degree univ E v := by
  refine card_bij (fun a _ => a.val)
    (fun a ha => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩)
    (fun _ _ _ _ e => Subtype.ext e) ?_
  intro w hw
  have he := (mem_filter.mp hw).2
  exact ⟨⟨w,mem_filter.mpr ⟨mem_univ _,h w he⟩⟩,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩


/-- The conditional bound stated on a single nonempty vertex set with
ordinary cycles. A symmetric adjacency relation with a bipartition
represents a simple undirected bipartite graph. -/
theorem bipartite_alternative [Nonempty V] {t : ℕ} (he : t % 2 = 0)
    (ex : Exclusion 2 (t-2))
    (E : V → V → Prop) (hs : ∀ v w, E v w → E w v)
    (hbi : Bipartite E) (hd : ∀ v, degree univ E v = 3)
    (hfree : ¬ HasPowerCycle univ E) : 4*t ≤ Fintype.card V ∨
      (Fintype.card V + 2 = 4*t ∧ 2*t ∣ 2^(2*t-1) ∧ ¬ Exclusion 0 t) := by
  obtain ⟨p,hp⟩ := hbi
  let q (v : V) := ¬ p v
  let R (a : ↥(side p)) (b : ↥(side q)) := E a.val b.val
  have hc (a : ↥(side p)) : #(col R a) = 3 := by
    have h : ∀ w, E a.val w → q w := fun w hw => (hp _ _ hw).mp (side_mem a)
    exact (side_degree q E a.val h).trans (hd a.val)
  have hr (b : ↥(side q)) : #(row R univ b) = 3 := by
    have h : ∀ w, E b.val w → p w :=
      fun w hw => (hp w b.val (hs _ _ hw)).mpr (side_mem b)
    rw [← hd b.val, ← side_degree p E b.val h]
    apply congrArg Finset.card
    ext a
    simp only [row, R, mem_filter, mem_univ, true_and]
    exact ⟨hs _ _,hs _ _⟩
  have hn : ¬ HasBipartitePowerCycle R := by
    intro h
    apply hfree
    refine interleave Subtype.val Subtype.val Subtype.val_injective Subtype.val_injective ?_
      hs (fun _ _ h => h) h
    intro a b hab
    exact side_mem b (hab ▸ side_mem a)
  rw [← side_size p]
  exact sphere_alternative he ex R (by rw [side_size p]; exact Fintype.card_pos) hc hr hn

theorem bipartite_bound [Nonempty V] {t : ℕ} (he : t % 2 = 0)
    (hdiv : ¬ (2*t ∣ 2^(2*t-1))) (ex : Exclusion 2 (t-2))
    (E : V → V → Prop) (hs : ∀ v w, E v w → E w v)
    (hbi : Bipartite E) (hd : ∀ v, degree univ E v = 3)
    (hfree : ¬ HasPowerCycle univ E) : 4*t ≤ Fintype.card V := by
  exact (bipartite_alternative he ex E hs hbi hd hfree).resolve_right (fun h => hdiv h.2.1)

theorem ordinary_bipartite_136 [Nonempty V] (ex : Exclusion 2 32)
    (E : V → V → Prop) (hs : ∀ v w, E v w → E w v)
    (hbi : Bipartite E) (hd : ∀ v, degree univ E v = 3)
    (hfree : ¬ HasPowerCycle univ E) : 136 ≤ Fintype.card V :=
  bipartite_bound (t := 34) (by decide) (by decide) ex E hs hbi hd hfree

theorem ordinary_bipartite_144 [Nonempty V] (ex : Exclusion 2 34)
    (E : V → V → Prop) (hs : ∀ v w, E v w → E w v)
    (hbi : Bipartite E) (hd : ∀ v, degree univ E v = 3)
    (hfree : ¬ HasPowerCycle univ E) : 144 ≤ Fintype.card V :=
  bipartite_bound (t := 36) (by decide) (by decide) ex E hs hbi hd hfree

#print axioms interleave
#print axioms bipartite_alternative
#print axioms bipartite_bound
#print axioms ordinary_bipartite_136
#print axioms ordinary_bipartite_144

end
end Erdos64
