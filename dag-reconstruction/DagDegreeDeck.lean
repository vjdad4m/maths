import DagUniversal
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

open Finset
open DagPathSquare DagUniversal
open scoped BigOperators

namespace DagDegreeDeck

set_option linter.unusedSectionVars false

theorem unique_profile {n : ℕ} (hn : 4 ≤ n) (x y : ℕ → ℕ)
    (hx : ∀ k, x k ≤ n+1) (hy : ∀ k, y k ≤ n+1)
    (hrec : ∀ k < n, (n-k)*x k + (k+1)*x (k+1) =
      (n-k)*y k + (k+1)*y (k+1)) : ∀ k ≤ n, x k = y k := by
  let a : ℕ → ℤ := fun k => (x k : ℤ) - y k
  have hbound (k : ℕ) : -(n+1 : ℤ) ≤ a k ∧ a k ≤ n+1 := by
    dsimp [a]
    have h1 : (x k : ℤ) ≤ (n : ℤ)+1 := by exact_mod_cast hx k
    have h2 : (y k : ℤ) ≤ (n : ℤ)+1 := by exact_mod_cast hy k
    omega
  have hr (k : ℕ) (hk : k < n) :
      ((n:ℤ)-k)*a k + (k+1:ℤ)*a (k+1) = 0 := by
    have ht := hrec k hk
    zify [hk.le] at ht
    dsimp [a]
    linear_combination ht
  have hn' : (4 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have htop : a n = 0 := by
    have v := hr (n-1) (by omega)
    have w := hr (n-2) (by omega)
    have h1 : n-1+1=n := by omega
    have h2 : n-2+1=n-1 := by omega
    rw [h1] at v
    rw [h2] at w
    have nv : ((n-1:ℕ):ℤ) = (n:ℤ)-1 := by omega
    have nw : ((n-2:ℕ):ℤ) = (n:ℤ)-2 := by omega
    rw [nv] at v
    rw [nw] at w
    have ee1 : a (n-1) = -(n:ℤ)*a n := by linarith
    have ee2 : 2*a (n-2) = ((n:ℤ)-1)*((n:ℤ)*a n) := by
      rw [ee1] at w
      linarith
    have hh := hbound (n-2)
    have prod : (2:ℤ)*((n:ℤ)+1) < ((n:ℤ)-1)*(n:ℤ) := by
      nlinarith [sq_nonneg ((n:ℤ)-4)]
    by_contra hz
    rcases lt_or_gt_of_ne hz with hneg | hpos
    · have hle : a n ≤ -1 := by omega
      have one := mul_le_mul_of_nonneg_left hle (show (0:ℤ) ≤ (n:ℤ) by positivity)
      have two := mul_le_mul_of_nonneg_left one (show (0:ℤ) ≤ (n:ℤ)-1 by omega)
      linarith [two]
    · have hge : 1 ≤ a n := by omega
      have one := mul_le_mul_of_nonneg_left hge (show (0:ℤ) ≤ (n:ℤ) by positivity)
      have two := mul_le_mul_of_nonneg_left one (show (0:ℤ) ≤ (n:ℤ)-1 by omega)
      linarith [two]
  have all (l : ℕ) (hl : l ≤ n) : a (n-l) = 0 := by
    induction l with
    | zero => simpa using htop
    | succ l ih =>
      have he := hr (n-(l+1)) (by omega)
      have e : n-(l+1)+1 = n-l := by omega
      rw [e, ih (by omega), mul_zero, add_zero] at he
      exact (mul_eq_zero.mp he).resolve_left (by omega)
  intro k hk
  have e : n-(n-k) = k := by omega
  have he := all (n-k) (Nat.sub_le _ _)
  rw [e] at he
  dsimp [a] at he
  omega


variable {α β : Type} [DecidableEq α] [DecidableEq β]

def indeg (G : α → α → Bool) (s : Finset α) (i : α) : ℕ :=
  (s.filter (fun j => j ≠ i ∧ G j i = true)).card

def profile (G : α → α → Bool) (s : Finset α) (k : ℕ) : ℕ :=
  (s.filter (fun i => indeg G s i = k)).card

theorem card_filter_iso {s : Finset α} {t : Finset β} (e : s ≃ t)
    (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q]
    (he : ∀ i : s, p i ↔ q (e i)) : (s.filter p).card = (t.filter q).card := by
  refine card_bij' (fun i hi => (e ⟨i,(mem_filter.mp hi).1⟩ : β))
    (fun j hj => (e.symm ⟨j,(mem_filter.mp hj).1⟩ : α)) (fun i hi => ?_) (fun j hj => ?_)
    (fun i _ => ?_) (fun j _ => ?_)
  · let x : s := ⟨i,(mem_filter.mp hi).1⟩
    exact mem_filter.mpr ⟨(e x).2, (he x).mp (mem_filter.mp hi).2⟩
  · let z : t := ⟨j,(mem_filter.mp hj).1⟩
    refine mem_filter.mpr ⟨(e.symm z).2,(he (e.symm z)).mpr ?_⟩
    simpa only [Equiv.apply_symm_apply] using (mem_filter.mp hj).2
  · exact congrArg (fun x : s => (x : α)) (e.symm_apply_apply _)
  · exact congrArg (fun x : t => (x : β)) (e.apply_symm_apply _)

theorem indeg_iso {G : α → α → Bool} {H : β → β → Bool}
    {s : Finset α} {t : Finset β} (e : FIso G s H t) (i : s) :
    indeg G s i = indeg H t (e.val i) := by
  apply card_filter_iso e.val
  intro j
  rw [e.property j i]
  have h : (j : α) ≠ (i : α) ↔ (e.val j : β) ≠ (e.val i : β) := by
    rw [ne_eq, ne_eq, Subtype.coe_inj, Subtype.coe_inj, e.val.injective.eq_iff]
  simp only [h]

theorem profile_iso {G : α → α → Bool} {H : β → β → Bool}
    {s : Finset α} {t : Finset β} (e : FIso G s H t) (k : ℕ) :
    profile G s k = profile H t k :=
  card_filter_iso e.val _ _ (fun i => by rw [indeg_iso e i])

theorem sum_card_profile {G H : Graph (n+1)} (hd : SameDeck G H) (k : ℕ) :
    (∑ p, profile G (univ.erase p) k) = ∑ p, profile H (univ.erase p) k := by
  obtain ⟨π,hπ⟩ := hd
  calc
    _ = ∑ p, profile H (univ.erase (π p)) k := by
      apply sum_congr rfl
      intro p _
      obtain ⟨σ,hσ⟩ := hπ p
      exact profile_iso (cardIso σ hσ) k
    _ = _ := Equiv.sum_comp π (fun p => profile H (univ.erase p) k)

theorem indeg_le (G : Graph (n+1)) (i : Fin (n+1)) : indeg G univ i ≤ n := by
  have h : univ.filter (fun j => j ≠ i ∧ G j i = true) ⊆ univ.erase i := by
    intro v hv
    exact mem_erase.mpr ⟨(mem_filter.mp hv).2.1,mem_univ _⟩
  have e := card_le_card h
  simpa [indeg] using e

theorem profile_recurrence (G : Graph (n+1)) (k : ℕ) :
    (∑ p, profile G (univ.erase p) k) =
      (n-k)*profile G univ k + (k+1)*profile G univ (k+1) := by
  classical
  have profile_sum (s : Finset (Fin (n+1))) (j : ℕ) :
      profile G s j = ∑ i ∈ s, if indeg G s i = j then 1 else 0 := by
    simp [profile]
  have expand (p : Fin (n+1)) :
      profile G (univ.erase p) k = ∑ i : Fin (n+1),
        if i = p then 0 else if indeg G (univ.erase p) i = k then 1 else 0 := by
    rw [profile_sum]
    trans ∑ i ∈ (univ.erase p : Finset (Fin (n+1))),
      if i = p then 0 else if indeg G (univ.erase p) i = k then 1 else 0
    · apply sum_congr rfl
      intro i hi
      rw [if_neg (mem_erase.mp hi).1]
    · symm
      rw [← sum_erase_add _ _ (mem_univ p)]
      simp only [eq_self, if_true, add_zero]
  rw [sum_congr rfl (fun p _ => expand p), sum_comm]
  have per (i : Fin (n+1)) :
      (∑ p : Fin (n+1), if i = p then 0 else if indeg G (univ.erase p) i = k then 1 else 0) =
        (n-k)*(if indeg G univ i = k then 1 else 0) +
          (k+1)*(if indeg G univ i = k+1 then 1 else 0) := by
    let a : Finset (Fin (n+1)) := univ.filter (fun j => j ≠ i ∧ G j i = true)
    let t : Finset (Fin (n+1)) := univ.erase i
    have hsub : a ⊆ t := fun _ hv => mem_erase.mpr ⟨(mem_filter.mp hv).2.1,mem_univ _⟩
    have hnbr : indeg G univ i = a.card := rfl
    have hdel (p : Fin (n+1)) : indeg G (univ.erase p) i = (a.erase p).card := by
      unfold indeg
      congr 1
      ext v
      simp only [a,mem_filter,mem_erase,mem_univ,true_and,and_true]
    have eqt : (∑ p : Fin (n+1), if i = p then 0 else
        if indeg G (univ.erase p) i = k then 1 else 0) =
        ∑ p ∈ t, if indeg G (univ.erase p) i = k then 1 else 0 := by
      rw [← sum_erase_add _ _ (mem_univ i)]
      simp only [eq_self, if_true, add_zero]
      exact sum_congr rfl (fun p hp => if_neg (mem_erase.mp hp).1.symm)
    rw [eqt]
    have eqfilter : t.filter (fun p => p ∈ a) = a := by
      ext p
      exact ⟨fun hp => (mem_filter.mp hp).2,fun hp => mem_filter.mpr ⟨hsub hp,hp⟩⟩
    have eqdiff : t.filter (fun p => p ∉ a) = t \ a := by ext p; simp
    rw [← sum_filter_add_sum_filter_not t (fun p => p ∈ a), eqfilter, eqdiff]
    trans a.card*(if a.card = k+1 then 1 else 0) +
      (n-a.card)*(if a.card = k then 1 else 0)
    · congr 1
      · apply sum_const_nat
        intro p hp
        rw [hdel,card_erase_of_mem hp]
        have hs : 0 < a.card := card_pos.mpr ⟨p,hp⟩
        have he : a.card - 1 = k ↔ a.card = k+1 := by omega
        simp [he]
      · have hc : (t \ a).card = n-a.card := by
          rw [card_sdiff_of_subset hsub]
          simp [t]
        rw [← hc]
        apply sum_const_nat
        intro p hp
        rw [hdel, erase_eq_of_notMem (mem_sdiff.mp hp).2]
    · rw [hnbr]
      by_cases h : a.card = k+1 <;> by_cases h' : a.card = k <;> simp [h,h',add_comm]
  rw [sum_congr rfl (fun i _ => per i), sum_add_distrib, ← mul_sum, ← mul_sum]
  simp only [← profile_sum]

/-- In-degree multiplicities excluding loops are determined by the full
vertex-deleted deck at order at least five. -/
theorem reconstruct_indeg_profile {G H : Graph (n+1)} (hn : 4 ≤ n)
    (hd : SameDeck G H) (k : ℕ) : profile G univ k = profile H univ k := by
  by_cases hk : k ≤ n
  · apply unique_profile hn (profile G univ) (profile H univ) _ _ _ k hk
    · intro j
      simpa [profile] using card_filter_le (s := (univ : Finset (Fin (n+1)))) (p := fun i => indeg G univ i = j)
    · intro j
      simpa [profile] using card_filter_le (s := (univ : Finset (Fin (n+1)))) (p := fun i => indeg H univ i = j)
    · intro j _
      rw [← profile_recurrence, ← profile_recurrence, sum_card_profile hd]
  · have zero (X : Graph (n+1)) : profile X univ k = 0 := by
      unfold profile
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h := indeg_le X x
      exact hk ((mem_filter.mp hx).2 ▸ h)
    rw [zero G,zero H]

#print axioms reconstruct_indeg_profile

end DagDegreeDeck
