import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Perm.Basic

/-! Degree-list audit for the order-six subcubic cograph problem. -/
namespace SmallResidue
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
private def hhTail (d : ℕ) (xs : List ℕ) : List ℕ :=
  (xs.take d).map Nat.pred ++ xs.drop d

private def descending (xs : List ℕ) : List ℕ := xs.insertionSort (fun a b=>b≤a)

private def residueAux : ℕ → List ℕ → ℕ
  | 0, xs => xs.length
  | fuel+1, xs => match descending xs with
    | [] => 0
    | d :: tail => if d = 0 then tail.length + 1 else residueAux fuel (hhTail d tail)

/-- Re-sort in descending order, delete the maximum, and subtract one
from the next that many degrees, until the list is all zero. -/
def residueSequence (xs : List ℕ) : ℕ := residueAux xs.length xs

theorem descending_equals_mergeSort (xs : List ℕ) :
    descending xs = xs.mergeSort (fun a b=>decide (b≤a)) := by
  symm
  exact List.mergeSort_eq_insertionSort (fun a b : ℕ=>b≤a) xs

private theorem descending_perm (xs : List ℕ) : (descending xs).Perm xs :=
  List.perm_insertionSort _ xs

private theorem descending_sorted (xs : List ℕ) :
    (descending xs).Pairwise (fun a b => b ≤ a) :=
  List.pairwise_insertionSort _ xs

private theorem descending_of_perm {a b : List ℕ} (perm : a.Perm b)
    (sorted : b.Pairwise (fun x y => y ≤ x)) : descending a = b :=
  ((descending_perm a).trans perm).eq_of_pairwise
    (fun _ _ _ _ hab hba => le_antisymm hba hab) (descending_sorted a) sorted

/-- Relabeling a degree list does not change its residue. -/
theorem residue_perm {a b : List ℕ} (h : a.Perm b) :
    residueSequence a = residueSequence b := by
  have sorted : descending a = descending b :=
    descending_of_perm (h.trans (descending_perm b).symm) (descending_sorted b)
  unfold residueSequence
  rw [h.length_eq]
  cases b.length with
  | zero => exact h.length_eq
  | succ n => rw [residueAux,residueAux,sorted]



private theorem hhTail_len (d : ℕ) (xs : List ℕ) : (hhTail d xs).length=xs.length := by
  simp [hhTail]
  omega

private theorem aux_pos (f : ℕ) (xs : List ℕ) (hx : xs≠[])
    (small : ∀ d∈xs,d<xs.length) : 1≤residueAux f xs := by
  induction f generalizing xs with
  | zero => have h := List.length_pos_iff.mpr hx; change 1≤xs.length; omega
  | succ f ih =>
    have hp := descending_perm xs
    cases e : descending xs with
    | nil =>
      rw [e] at hp
      exact (hx (List.perm_nil.mp hp.symm)).elim
    | cons d t =>
      rw [e] at hp
      rw [residueAux,e]
      change 1≤(if d=0 then t.length+1 else residueAux f (hhTail d t))
      by_cases z : d=0
      · simp [z]
      · rw [if_neg z]
        have len := hp.length_eq
        have h := small d (hp.mem_iff.mp List.mem_cons_self)
        have dlen : d≤t.length := by simp at len; omega
        have hmax := descending_sorted xs
        rw [e] at hmax
        have hmax' (v) (hv : v∈t) := (List.pairwise_cons.mp hmax).1 v hv
        apply ih
        · intro e
          have q := hhTail_len d t
          rw [e] at q
          simp at q
          omega
        · rw [hhTail_len]
          intro v hv
          unfold hhTail at hv
          rcases List.mem_append.mp hv with hv|hv
          · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
            have ww := hmax' w (List.mem_of_mem_take hw)
            simp only [Nat.pred_eq_sub_one]
            omega
          · have ww := hmax' v (List.mem_of_mem_drop hv)
            have strict : d<t.length := by
              by_contra! inv
              have zero := List.drop_eq_nil_of_le inv
              rw [zero] at hv
              exact (List.not_mem_nil hv)
            omega

theorem residue_nonempty (xs : List ℕ) (hx : xs≠[]) (small : ∀ d∈xs,d<xs.length) :
    1≤residueSequence xs := aux_pos xs.length xs hx small

private def canonical (a b c : ℕ) : List ℕ :=
  List.replicate c 3++List.replicate b 2++List.replicate a 1

private theorem audit : ∀ a b c : Fin 7,
    2≤a.val+b.val+c.val → a.val+b.val+c.val≤6 →
    (0<b.val → 2<a.val+b.val+c.val) → (0<c.val → 3<a.val+b.val+c.val) →
    (a.val+2*b.val+3*c.val)%2=0 →
    residueSequence (canonical a.val b.val c.val)<2 →
    (a.val=2 ∧ b.val=0 ∧ c.val=0) ∨
    (a.val=0 ∧ b.val=3 ∧ c.val=0) ∨
    (a.val=1 ∧ b.val=0 ∧ c.val=3) ∨
    (a.val=0 ∧ b.val=0 ∧ c.val=4) := by decide +kernel

theorem degree_list_exception (xs : List ℕ) (lo : 2≤xs.length) (hi : xs.length≤6)
    (between : ∀ x∈xs,1≤x ∧ x≤3) (bounded : ∀ x∈xs,x<xs.length) (even : xs.sum%2=0) (r : residueSequence xs<2) :
    xs.Perm [1,1] ∨ xs.Perm [2,2,2] ∨ xs.Perm [3,3,3,1] ∨ xs.Perm [3,3,3,3] := by
  let a := xs.count 1
  let b := xs.count 2
  let c := xs.count 3
  have perm : xs.Perm (canonical a b c) := by
    apply List.perm_iff_count.mpr
    intro x
    by_cases x1 : x=1
    · subst x
      simp [canonical,a,List.count_replicate]
    by_cases x2 : x=2
    · subst x
      simp [canonical,b,List.count_replicate]
    by_cases x3 : x=3
    · subst x
      simp [canonical,c,List.count_replicate]
    have absent : x∉xs := by
      intro h
      have z := between x h
      omega
    have e1 : (1:ℕ)≠x := Ne.symm x1
    have e2 : (2:ℕ)≠x := Ne.symm x2
    have e3 : (3:ℕ)≠x := Ne.symm x3
    simp [canonical,List.count_replicate,List.count_eq_zero.mpr absent,x1,x2,x3,e1,e2,e3]
  have l : xs.length=a+b+c := by
    have h := perm.length_eq
    simp only [canonical,List.length_append,List.length_replicate] at h
    omega
  have s : xs.sum=a+2*b+3*c := by
    have h := perm.sum_eq
    simp [canonical,Nat.mul_comm] at h
    omega
  let A : Fin 7 := ⟨a,by omega⟩
  let B : Fin 7 := ⟨b,by omega⟩
  let C : Fin 7 := ⟨c,by omega⟩
  have checked := audit A B C (by change 2≤a+b+c; omega) (by change a+b+c≤6; omega)
    (by
      change 0<b → 2<a+b+c
      intro p
      rw [←l]
      exact bounded 2 (List.count_pos_iff.mp p))
    (by
      change 0<c → 3<a+b+c
      intro p
      rw [←l]
      exact bounded 3 (List.count_pos_iff.mp p))
    (by change (a+2*b+3*c)%2=0; rwa [←s])
    (by change residueSequence (canonical a b c)<2; rwa [←residue_perm perm])
  change (a=2 ∧ b=0 ∧ c=0) ∨ (a=0 ∧ b=3 ∧ c=0) ∨
    (a=1 ∧ b=0 ∧ c=3) ∨ (a=0 ∧ b=0 ∧ c=4) at checked
  rcases checked with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩
  · exact Or.inl (by simpa [canonical,ha,hb,hc] using perm)
  · exact Or.inr (Or.inl (by simpa [canonical,ha,hb,hc] using perm))
  · exact Or.inr (Or.inr (Or.inl (by simpa [canonical,ha,hb,hc] using perm)))
  · exact Or.inr (Or.inr (Or.inr (by simpa [canonical,ha,hb,hc] using perm)))

#print axioms degree_list_exception
end SmallResidue
