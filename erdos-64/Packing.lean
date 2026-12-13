import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Push

/-!
# Dyadic weights in a binary family

An application is the binary cycle space of a graph. A word here is an
edge set and can have several components. This result alone gives no
connectedness conclusion.
-/

namespace Erdos64.Packing
open Finset
open scoped symmDiff Classical

private theorem pair_sum (f : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ range (m*2), f i = ∑ i ∈ range m, (f (2*i) + f (2*i+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_succ _ (m * 2 + 1), sum_range_succ _ (m * 2),
      ih, sum_range_succ, Nat.mul_comm m 2, add_assoc]

private theorem sum_mod {ι : Type} {s : Finset ι} {f g : ι → ℕ}
    (h : ∀ i ∈ s, f i % 2 = g i % 2) :
    (∑ i ∈ s, f i) % 2 = (∑ i ∈ s, g i) % 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    have := ih (fun i hi => h i (mem_insert_of_mem hi))
    have := h a (mem_insert_self _ _)
    omega

private theorem double (w i : ℕ) :
    (2*w).choose (2*i) % 2 = w.choose i % 2 ∧
    (2*w).choose (2*i+1) % 2 = 0 := by
  induction w generalizing i with
  | zero =>
    cases i with
    | zero => decide
    | succ i =>
      simp only [Nat.mul_zero, Nat.choose_eq_zero_of_lt (show 0 < 2*(i+1) by omega),
        Nat.choose_eq_zero_of_lt (show 0 < 2*(i+1)+1 by omega),
        Nat.choose_eq_zero_of_lt (show 0 < i+1 by omega)]
      decide
  | succ w ih =>
    cases i with
    | zero => simp [Nat.choose_one_right]
    | succ i =>
      obtain ⟨a,b⟩ := ih i
      obtain ⟨c,d⟩ := ih (i+1)
      rw [Nat.mul_succ] at c d
      simp only [Nat.add_assoc, Nat.reduceAdd] at d
      rw [Nat.mul_succ,Nat.mul_succ 2 i]
      simp only [Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd]
      omega

private theorem odd (w i : ℕ) :
    ((2*w+1).choose (2*i) + (2*w+1).choose (2*i+1)) % 2 = 0 := by
  cases i with
  | zero => simp [Nat.choose_one_right]; omega
  | succ i =>
    have b := (double w i).2
    have d := (double w (i+1)).2
    rw [Nat.mul_succ] at d ⊢
    simp only [Nat.add_assoc, Nat.reduceAdd] at d
    simp only [Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd]
    omega

/-- Summing the first 2^k binomial coefficients detects divisibility
of the row index by 2^k, modulo two. -/
theorem binomial (k w : ℕ) :
    (∑ i ∈ range (2^k), w.choose i) % 2 = if 2^k ∣ w then 1 else 0 := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pair_sum]
    obtain ⟨v,rfl⟩ | ⟨v,rfl⟩ : (∃ v, w = 2*v) ∨ ∃ v, w = 2*v+1 := by
      by_cases hw : w % 2 = 0
      · exact Or.inl ⟨w/2, by omega⟩
      · exact Or.inr ⟨w/2, by omega⟩
    · have eq : 2^k * 2 ∣ 2*v ↔ 2^k ∣ v := by
            rw [Nat.mul_comm (2^k), Nat.mul_dvd_mul_iff_left (by decide)]
      simp only [eq]
      rw [← ih]
      apply sum_mod
      intro i _
      obtain ⟨a,b⟩ := double v i
      omega
    · have h : ¬ 2^k * 2 ∣ 2*v + 1 := by
        intro hd
        have := Nat.mod_eq_zero_of_dvd (show 2 ∣ 2*v+1 from dvd_trans (dvd_mul_left _ _) hd)
        omega
      rw [if_neg h]
      exact (sum_mod (g := fun _ => 0) (fun i _ => odd v i)).trans (by simp)

variable {A : Type} [Fintype A]

/-- A nonempty affine binary family is closed under triple symmetric
difference. The empty family also satisfies this closure condition. -/
def AffineFamily (C : Finset (Finset A)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, z ∆ (x ∆ y) ∈ C

omit [Fintype A] in
private theorem partition_at (s : Finset (Finset A)) (a : A) :
    #(s.filter fun z => a ∈ z) + #(s.filter fun z => a ∉ z) = #s := by
  rw [card_filter,card_filter,← sum_add_distrib]
  rw [sum_const_nat (m := 1)]
  · simp
  · intro z _
    by_cases h : a ∈ z <;> simp [h]

omit [Fintype A] in
private theorem column (C : Finset (Finset A))
    (add : AffineFamily C)
    (t : Finset A) (small : 2^(#t) < #C) :
    (∑ x ∈ C, (if t ⊆ x then 1 else 0 : ℕ)) % 2 = 0 := by
  have hc : #t.powerset < #C := by rwa [card_powerset]
  obtain ⟨x,hx,y,hy,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := fun z => z ∩ t) hc (fun z _ => mem_powerset.mpr inter_subset_right)
  let d := x ∆ y
  have out (i : A) (hi : i ∈ t) : i ∉ d := by
    have hi' : i ∈ x ∩ t ↔ i ∈ y ∩ t := by rw [eq]
    simp only [mem_inter,hi,and_true] at hi'
    simp [d,mem_symmDiff,hi']
  have same (z : Finset A) : t ⊆ z ∆ d ↔ t ⊆ z := by
    constructor
    · intro h i hi
      simpa [mem_symmDiff,out i hi] using h hi
    · intro h i hi
      simp [mem_symmDiff,out i hi,h hi]
  obtain ⟨a,ha⟩ := symmDiff_nonempty.mpr ne
  change a ∈ d at ha
  have inv (z : Finset A) : z ∆ d ∆ d = z := by
    ext i
    by_cases h : i ∈ d <;> simp [mem_symmDiff,h]
  let D := C.filter fun x => t ⊆ x
  have closed (z : Finset A) (hz : z ∈ D) : z ∆ d ∈ D :=
    mem_filter.mpr ⟨add x hx y hy z (mem_filter.mp hz).1,(same z).mpr (mem_filter.mp hz).2⟩
  have flip (z : Finset A) : a ∈ z ∆ d ↔ a ∉ z := by simp [mem_symmDiff,ha]
  have equal : #(D.filter fun z => a ∈ z) = #(D.filter fun z => a ∉ z) := by
    refine card_bij (fun z _ => z ∆ d) ?_ ?_ ?_
    · intro z hz
      obtain ⟨hz,hm⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨closed z hz,fun h => (flip z).mp h hm⟩
    · intro u _ v _ h
      simpa only [inv] using congrArg (fun z => z ∆ d) h
    · intro z hz
      obtain ⟨hz,hm⟩ := mem_filter.mp hz
      exact ⟨z ∆ d,mem_filter.mpr ⟨closed z hz,(flip z).mpr hm⟩,inv z⟩
  rw [← card_filter]
  change #D % 2 = 0
  have e := partition_at D a
  omega

theorem affine_even (k : ℕ) (C : Finset (Finset A))
    (add : AffineFamily C) (large : 2^(2^k) ≤ #C) :
    (∑ x ∈ C, (if 2^k ∣ #x then 1 else 0 : ℕ)) % 2 = 0 := by
  have count (x : Finset A) (i : ℕ) :
      (#x).choose i = ∑ t ∈ powersetCard i (univ : Finset A),
        (if t ⊆ x then 1 else 0 : ℕ) := by
    rw [← sum_filter]
    have e : (powersetCard i (univ : Finset A)).filter (fun t => t ⊆ x) =
        powersetCard i x := by
      ext t
      simp [mem_powersetCard,and_comm]
    rw [e]
    simp [card_powersetCard]
  have h : (∑ x ∈ C, (if 2^k ∣ #x then 1 else 0 : ℕ)) % 2 = 0 := by
    trans (∑ x ∈ C, ∑ i ∈ range (2^k), (#x).choose i) % 2
    · apply sum_mod
      intro x _
      rw [binomial]
      split <;> decide
    simp only [count]
    rw [sum_comm]
    apply (sum_mod (g := fun _ => 0) _).trans (by simp)
    intro i hi
    rw [sum_comm]
    apply (sum_mod (g := fun _ => 0) _).trans (by simp)
    intro t ht
    apply column C add t
    rw [(mem_powersetCard.mp ht).2]
    exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (mem_range.mp hi)) large
  exact h

private theorem next_word (k : ℕ) (C : Finset (Finset A))
    (add : AffineFamily C) (large : 2^(2^k) ≤ #C)
    (x : Finset A) (hx : x ∈ C) (hdiv : 2^k ∣ #x) :
    ∃ y ∈ C, 2^k ∣ #y ∧ y ≠ x := by
  have h := affine_even k C add large
  by_contra hnone
  rw [sum_eq_single_of_mem x hx] at h
  · simp [hdiv] at h
  · intro y hy hne
    exact if_neg (fun hd => hnone ⟨y,hy,hd,hne⟩)

/-- Splitting at a coordinate where two good words differ gives two
equal affine halves, each still containing a good word. -/
theorem multiplicity (k d : ℕ) (C : Finset (Finset A))
    (add : AffineFamily C) (large : 2^(2^k+d) ≤ #C)
    (witness : ∃ x ∈ C, 2^k ∣ #x) :
    2^(d+1) ≤ #(C.filter fun x => 2^k ∣ #x) := by
  induction d generalizing C with
  | zero =>
    obtain ⟨x,hx,hdiv⟩ := witness
    obtain ⟨y,hy,hd,hne⟩ := next_word k C add large x hx hdiv
    have le : ({y,x} : Finset (Finset A)) ⊆ C.filter (fun z => 2^k ∣ #z) := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_filter.mpr ⟨hy,hd⟩
      · rw [mem_singleton.mp hz]
        exact mem_filter.mpr ⟨hx,hdiv⟩
    simpa [hne] using card_le_card le
  | succ d ih =>
    rw [← Nat.add_assoc,pow_succ] at large
    obtain ⟨x,hx,hdiv⟩ := witness
    obtain ⟨y,hy,hd,hne⟩ := next_word k C add
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right (2^k) d)).trans
        (by omega)) x hx hdiv
    obtain ⟨a,ha⟩ := symmDiff_nonempty.mpr hne
    let D := y ∆ x
    have flip (z : Finset A) : a ∈ z ∆ D ↔ a ∉ z := by
      have ha' : a ∈ D := ha
      simp [mem_symmDiff,ha']
    have inv (z : Finset A) : z ∆ D ∆ D = z := by
      ext i
      by_cases h : i ∈ D <;> simp [mem_symmDiff,h]
    let L := C.filter fun z => a ∈ z
    let R := C.filter fun z => a ∉ z
    have equal : #L = #R := by
      refine card_bij (fun z _ => z ∆ D) ?_ ?_ ?_
      · intro z hz
        obtain ⟨hz,hm⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨add y hy x hx z hz,fun h => (flip z).mp h hm⟩
      · intro u _ v _ h
        simpa only [inv] using congrArg (fun z => z ∆ D) h
      · intro z hz
        obtain ⟨hz,hm⟩ := mem_filter.mp hz
        exact ⟨z ∆ D,mem_filter.mpr ⟨add y hy x hx z hz,(flip z).mpr hm⟩,inv z⟩
    have size : #L + #R = #C := partition_at C a
    have hl : AffineFamily L := by
      intro u hu v hv w hw
      obtain ⟨hu,au⟩ := mem_filter.mp hu
      obtain ⟨hv,av⟩ := mem_filter.mp hv
      obtain ⟨hw,aw⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨add u hu v hv w hw,by simp [mem_symmDiff,au,av,aw]⟩
    have hr : AffineFamily R := by
      intro u hu v hv w hw
      obtain ⟨hu,au⟩ := mem_filter.mp hu
      obtain ⟨hv,av⟩ := mem_filter.mp hv
      obtain ⟨hw,aw⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨add u hu v hv w hw,by simp [mem_symmDiff,au,av,aw]⟩
    have good : (∃ z ∈ L, 2^k ∣ #z) ∧ (∃ z ∈ R, 2^k ∣ #z) := by
      rcases mem_symmDiff.mp ha with ⟨ay,ax⟩ | ⟨ax,ay⟩
      · exact ⟨⟨y,mem_filter.mpr ⟨hy,ay⟩,hd⟩,⟨x,mem_filter.mpr ⟨hx,ax⟩,hdiv⟩⟩
      · exact ⟨⟨x,mem_filter.mpr ⟨hx,ax⟩,hdiv⟩,⟨y,mem_filter.mpr ⟨hy,ay⟩,hd⟩⟩
    have left := ih L hl (by omega) good.1
    have right := ih R hr (by omega) good.2
    have total : #(L.filter (fun z => 2^k ∣ #z)) + #(R.filter (fun z => 2^k ∣ #z)) =
        #(C.filter (fun z => 2^k ∣ #z)) := by
      simpa only [L,R,filter_filter,and_comm] using
        (partition_at (C.filter (fun z => 2^k ∣ #z)) a)
    rw [pow_succ _ (d+1)]
    omega

theorem many (k : ℕ) (C : Finset (Finset A)) (zero : ∅ ∈ C)
    (add : ∀ x ∈ C, ∀ y ∈ C, x ∆ y ∈ C) (large : 2^(2^k) ≤ #C) :
    ∃ x ∈ C, x.Nonempty ∧ 2^k ∣ #x := by
  have aff : AffineFamily C := fun x hx y hy z hz => add z hz _ (add x hx y hy)
  obtain ⟨x,hx,hd,hne⟩ := next_word k C aff large ∅ zero (by simp)
  exact ⟨x,hx,nonempty_iff_ne_empty.mpr hne,hd⟩

theorem dyadic_weight (k : ℕ) (C : Finset (Finset A)) (zero : ∅ ∈ C)
    (add : ∀ x ∈ C, ∀ y ∈ C, x ∆ y ∈ C) (large : 2^(2^k) ≤ #C)
    (cap : ∀ x ∈ C, #x < 3 * 2^k) :
    ∃ x ∈ C, #x = 2^k ∨ #x = 2^(k+1) := by
  obtain ⟨x,hx,hne,r,hr⟩ := many k C zero add large
  have hpos := card_pos.mpr hne
  have hlt : r < 3 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^k)
    rw [← hr, Nat.mul_comm]
    exact cap x hx
  refine ⟨x,hx,?_⟩
  have h : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases h with rfl | rfl | rfl
  · simp [hr] at hpos
  · exact Or.inl (by simpa using hr)
  · exact Or.inr (by rwa [pow_succ])

#print axioms binomial
#print axioms affine_even
#print axioms multiplicity
#print axioms many
#print axioms dyadic_weight
end Erdos64.Packing
