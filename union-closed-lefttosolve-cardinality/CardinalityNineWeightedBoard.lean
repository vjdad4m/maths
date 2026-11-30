import CardinalityNineManySevensNoEightBoard
import CardinalityNineDirectCredit
import CardinalityLargeTopFewRanks

namespace UnionClosedBoundary
open Finset
namespace NineMask

def maskScore (q a : ℕ) : ℤ :=
  (2*(width a : ℤ)+1)*((width a : ℤ)+width q-width (q ||| a)) -
    ((width a : ℤ)+1)*width q

def debit (q a : ℕ) : ℕ := (-maskScore q a).toNat

def groupDebit (w : ℕ → ℕ) (l : List ℕ) : ℕ := (l.map w).foldr max 0

theorem le_groupDebit (w : ℕ → ℕ) (l : List ℕ) {a : ℕ} (h : a ∈ l) :
    w a ≤ groupDebit w l := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    change w a ≤ max (w x) (groupDebit w xs)
    rcases List.mem_cons.mp h with rfl|h
    · exact le_max_left ..
    · exact (ih h).trans (le_max_right ..)

def groupsDebit (w : ℕ → ℕ) (L : List (List ℕ)) : ℕ := (L.map (groupDebit w)).sum

theorem groupsDebit_bound
    (w : ℕ → ℕ) (L : List (List ℕ)) (R : Finset ℕ)
    (hc : ∀ a ∈ R, a ∈ L.flatten)
    (hcap : ∀ l ∈ L, ∀ a ∈ R, a ∈ l → ∀ b ∈ R, b ∈ l → a = b) :
    (∑ a ∈ R, w a) ≤ groupsDebit w L := by
  classical
  induction L generalizing R with
  | nil =>
    have h : R = ∅ := eq_empty_iff_forall_notMem.mpr (fun a ha => List.not_mem_nil (hc a ha))
    simp [h,groupsDebit]
  | cons l L ih =>
    let S := R.filter (· ∈ l)
    have hS : S ⊆ R := filter_subset _ _
    have lcap (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) : a = b :=
      hcap l (List.mem_cons_self ..) a (hS ha) (mem_filter.mp ha).2 b (hS hb) (mem_filter.mp hb).2
    have hsmall : (∑ a ∈ S, w a) ≤ groupDebit w l := by
      by_cases he : S.Nonempty
      · obtain ⟨a,ha⟩ := he
        have hs : S = {a} := by
          ext b
          simp only [mem_singleton]
          exact ⟨fun hb => lcap b hb a ha,fun e => e.symm ▸ ha⟩
        rw [hs,sum_singleton]
        exact le_groupDebit w l (mem_filter.mp ha).2
      · rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
        exact Nat.zero_le _
    have hin (a : ℕ) (ha : a ∈ R \ S) : a ∈ L.flatten := by
      obtain ⟨hr,hs⟩ := mem_sdiff.mp ha
      have hl : a ∉ l := fun hl => hs (mem_filter.mpr ⟨hr,hl⟩)
      have hh := hc a hr
      rw [List.flatten_cons,List.mem_append] at hh
      exact hh.resolve_left hl
    have q := ih (R \ S) hin
      (fun z hz a ha hza b hb hzb => hcap z (List.mem_cons_of_mem _ hz)
        a (mem_sdiff.mp ha).1 hza b (mem_sdiff.mp hb).1 hzb)
    have hsum := sum_sdiff (f := w) hS
    change (∑ a ∈ R, w a) ≤ groupDebit w l + groupsDebit w L
    omega

theorem listSumDistinct (l : List ℕ) (h : l.Nodup) (f : ℕ → ℤ) :
    (l.map f).sum = ∑ a ∈ l.toFinset, f a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    simp only [List.map_cons,List.sum_cons,List.toFinset_cons,ih hl]
    rw [sum_insert (fun hm => ha (List.mem_toFinset.mp hm))]
end NineMask

open NineMask
variable {V : Type*} [DecidableEq V]

/-- A board partitions possible negative members into incompatible buckets.
Charge each bucket's largest individual debit and one optional empty member. -/
theorem cardinalityWeighted_nine_weighted_board
    (F : Finset (Finset V)) (U Q : Finset V) (enc : Finset V → ℕ)
    (hQ : Q ⊆ U) (hsub : ∀ A ∈ F, A ⊆ U)
    (rank : ∀ A ⊆ U, width (enc A) = A.card)
    (join : ∀ A B, enc (A ∪ B) = enc A ||| enc B)
    (inj : ∀ A ⊆ U, ∀ B ⊆ U, enc A = enc B → A = B)
    (H : List ℕ) (L : List (List ℕ)) (hnodup : H.Nodup)
    (hk : H.toFinset ⊆ F.image enc)
    (hc : ∀ A ∈ F, enc A ∉ H → A.Nonempty → maskScore (enc Q) (enc A) < 0 → enc A ∈ L.flatten)
    (hcap : ∀ l ∈ L, ∀ A ∈ F, enc A ∈ l → ∀ B ∈ F, enc B ∈ l → enc A = enc B)
    (hpos : (groupsDebit (debit (enc Q)) L : ℤ) < (H.map (maskScore (enc Q))).sum) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let q := enc Q
  let M := F.image enc
  let top := H.toFinset
  let tail := M \ top
  let R := tail.filter (fun a => a ∈ L.flatten)
  have relate (A : Finset V) (hA : A ⊆ U) :
      maskScore q (enc A) = ∑ k ∈ Q, contribution k A := by
    unfold maskScore
    rw [restricted_contribution]
    dsimp only [q]
    rw [← join Q A,rank A hA,rank Q hQ,rank _ (union_subset hQ hA)]
    have bal := card_union_add_card_inter A Q
    rw [union_comm A Q] at bal
    have z : (A.card : ℤ) + Q.card - (Q ∪ A).card = (A ∩ Q).card := by omega
    rw [z]
  have hRcap (l : List ℕ) (hl : l ∈ L) (a : ℕ) (ha : a ∈ R) (haL : a ∈ l)
      (b : ℕ) (hb : b ∈ R) (hbL : b ∈ l) : a = b := by
    have ma : a ∈ M := (mem_sdiff.mp (mem_filter.mp ha).1).1
    have mb : b ∈ M := (mem_sdiff.mp (mem_filter.mp hb).1).1
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ma
    obtain ⟨B,hB,rfl⟩ := mem_image.mp mb
    exact hcap l hl A hA haL B hB hbL
  have hR := groupsDebit_bound (debit q) L R (fun a ha => (mem_filter.mp ha).2) hRcap
  have term (a : ℕ) (ha : a ∈ tail) :
      -(if a ∈ L.flatten then (debit q a : ℤ) else 0) -
      (if a = enc ∅ then (Q.card : ℤ) else 0) ≤ maskScore q a := by
    obtain ⟨ma,mt⟩ := mem_sdiff.mp ha
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ma
    by_cases hm : enc A ∈ L.flatten
    · have h : -(debit q (enc A) : ℤ) ≤ maskScore q (enc A) := by
        unfold debit
        omega
      rw [if_pos hm]
      apply le_trans _ h
      exact sub_le_self _ (by split <;> positivity)
    have hA' : enc A ∉ H := fun h => mt (List.mem_toFinset.mpr h)
    by_cases he : A.Nonempty
    · have hv : 0 ≤ maskScore q (enc A) := by
        by_contra! h'
        exact hm (hc A hA hA' he h')
      rw [if_neg hm,neg_zero]
      apply le_trans _ hv
      exact sub_le_self _ (by split <;> positivity)
    have h0 := not_nonempty_iff_eq_empty.mp he
    subst A
    have z : maskScore q (enc (∅ : Finset V)) = -(Q.card : ℤ) := by
      rw [relate _ (empty_subset _)]
      simp [contribution]
    simp [hm,z]
  have b := sum_le_sum term
  simp only [sum_sub_distrib,sum_neg_distrib,←sum_filter,sum_const,nsmul_eq_mul] at b
  change -(∑ a ∈ R, (debit q a : ℤ)) -
    ((tail.filter (fun a => a = enc ∅)).card : ℤ)*Q.card ≤ ∑ x ∈ tail, maskScore q x at b
  have et : (tail.filter (fun a => a = enc ∅)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha c hc
    exact (mem_filter.mp ha).2.trans ((mem_filter.mp hc).2.symm)
  have et' : ((tail.filter (fun a => a = enc ∅)).card : ℤ)*Q.card ≤ Q.card := by
    apply mul_le_of_le_one_left (by positivity)
    exact_mod_cast et
  have r' : (∑ a ∈ R, (debit q a : ℤ)) ≤ groupsDebit (debit q) L := by exact_mod_cast hR
  rw [listSumDistinct _ hnodup] at hpos
  have hsum := sum_sdiff (f := maskScore q) hk
  change (∑ a ∈ tail, maskScore q a) + (∑ a ∈ top, maskScore q a) =
    ∑ a ∈ M, maskScore q a at hsum
  have positive : -(Q.card : ℤ) < ∑ a ∈ M, maskScore q a := by
    change (groupsDebit (debit q) L : ℤ) < ∑ a ∈ top, maskScore q a at hpos
    omega
  have total : (∑ a ∈ M, maskScore q a) = ∑ k ∈ Q, score F k := by
    unfold M
    rw [sum_image (fun A ha B hb h => inj A (hsub _ ha) B (hsub _ hb) h)]
    rw [sum_congr rfl (fun A ha => relate A (hsub _ ha))]
    simp only [score,sum_comm (s := F)]
  rw [total] at positive
  by_contra! hn
  have hneg (k : V) (_ : k ∈ Q) : score F k ≤ -1 := by
    have bad : ¬ 0 ≤ score F k := fun h => (not_le_of_gt (hn k)) ((score_nonneg_iff F k).mp h)
    omega
  have hsum := sum_le_sum hneg
  rw [sum_const,nsmul_eq_mul] at hsum
  omega

#print axioms cardinalityWeighted_nine_weighted_board
end UnionClosedBoundary
