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
-/

namespace Erdos64
open Finset
open scoped symmDiff Classical
noncomputable section
variable {A B : Type}

private theorem sum_mono_nat {s : Finset A} {f g : A → ℕ}
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact Nat.add_le_add (h a (mem_insert_self a s))
      (ih fun i hi => h i (mem_insert_of_mem hi))

def succC {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, Nat.zero_lt_of_lt i.isLt⟩

private theorem step_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : succC i ≠ i := by
  unfold succC
  split <;> intro e <;> have := congrArg Fin.val e <;> dsimp at this <;> omega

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

private theorem syn_add (R : A → B → Prop) (s t : Finset A) :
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
    (hc : ∀ a, #(col R a) = 3) (hr : ∀ b, #(row R univ b) = 3)
    (hfree : ¬ HasBipartitePowerCycle R)
    {t : ℕ} (he : t % 2 = 0) (ex : Exclusion 2 (t-2))
    {s : Finset A} (hs : #(syn R s) = 2) : t ≤ #s := by
  have hpos : s.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hs
    simp [syn, row] at hs
  have hp := parity R s hc
  have hb := suppression hc (fun b => (hr b).le) hfree hpos hs (by decide) ex
  omega

private theorem unit_bound {R : A → B → Prop}
    (hc : ∀ a, #(col R a) = 3) (hr : ∀ b, #(row R univ b) = 3)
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


private def bit (f : B → Finset A) (a : A) (i : B) : ℕ := if a ∈ f i then 1 else 0
private def gap (f : B → Finset A) (a : A) (i : B) : ℕ := if a ∈ f i then 0 else 1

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

private theorem pair_sum (f : B → Finset A) :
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
  have hw := fun i => unit_bound hc hr hfree he ex2 (hf i)
  have hd (i j : B) (hij : i ≠ j) : t ≤ #(f i ∆ f j) := by
    apply pair_bound hc hr hfree he ex2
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
