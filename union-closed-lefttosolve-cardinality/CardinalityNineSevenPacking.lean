import CardinalityNineSevenOmissionGraph

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

/-- The packed degree profile has a singleton per mark, one interval
of unmarked neighbours per mark, then one two-point block per unmarked edge. -/
def sevenPackedSizes (o : ℕ) (d : ℕ → ℕ) (i : ℕ) :=
  if i < o then 1 else if i < o+o then d (i-o) else 2

theorem sevenPackedSize_small (o : ℕ) (d : ℕ → ℕ) (i : ℕ) (hi : i < o) :
    sevenPackedSizes o d i = 1 := by simp [sevenPackedSizes,hi]

theorem sevenPackedSize_leaf (o : ℕ) (d : ℕ → ℕ) (i : ℕ) (hi : i < o) :
    sevenPackedSizes o d (o+i) = d i := by
  simp [sevenPackedSizes,show ¬o+i<o by omega,show o+i<o+o by omega]

theorem sevenPackedSize_match (o : ℕ) (d : ℕ → ℕ) (i : ℕ) :
    sevenPackedSizes o d (o+o+i) = 2 := by
  simp [sevenPackedSizes,show ¬o+o+i<o by omega,show ¬o+o+i<o+o by omega]

theorem sevenPackedPrefix_first (o : ℕ) (d : ℕ → ℕ) (i : ℕ) (hi : i ≤ o) :
    blockPrefix (sevenPackedSizes o d) i = i := by
  unfold blockPrefix
  calc
    _ = ∑ j ∈ range i, (1 : ℕ) :=
      sum_congr rfl (fun j hj => sevenPackedSize_small o d j ((mem_range.mp hj).trans_le hi))
    _ = i := by simp

theorem sevenPackedPrefix_leaf (o : ℕ) (d : ℕ → ℕ) (i : ℕ) (hi : i ≤ o) :
    blockPrefix (sevenPackedSizes o d) (o+i) = o + blockPrefix d i := by
  unfold blockPrefix
  rw [sum_range_add]
  have h := sevenPackedPrefix_first o d o le_rfl
  unfold blockPrefix at h
  rw [h]
  congr 1
  exact sum_congr rfl (fun j hj => sevenPackedSize_leaf o d j ((mem_range.mp hj).trans_le hi))

theorem sevenPackedPrefix_match (o : ℕ) (d : ℕ → ℕ) (i : ℕ) :
    blockPrefix (sevenPackedSizes o d) (o+o+i) = o + blockPrefix d o + 2*i := by
  unfold blockPrefix
  rw [sum_range_add]
  have h := sevenPackedPrefix_leaf o d o le_rfl
  unfold blockPrefix at h
  rw [h]
  have eq : (∑ x ∈ range i, sevenPackedSizes o d (o+o+x)) = ∑ _ ∈ range i, (2:ℕ) :=
    sum_congr rfl (fun j _ => sevenPackedSize_match o d j)
  rw [eq]
  simp [Nat.mul_comm]

set_option maxHeartbeats 500000 in
/-- A relabeling packs all nontrivial components outside the marks without
making assumptions about the graph induced by the marks. -/
theorem encode_nine_omission_graph_blocks
    (U X : Finset V) (E : Finset (Finset V)) (hU : U.card = 9) (xu : X ⊆ U)
    (eSub : ∀ A ∈ E, A ⊆ U) (eSize : ∀ A ∈ E, A.card = 2)
    (eInter : ∀ A ∈ E, ∀ B ∈ E, A ≠ B → A ∩ B ⊆ X) :
    ∃ (mark : Fin X.card ≃ X) (edge : Fin (sevenOmissionMatching E X).card ≃ sevenOmissionMatching E X),
      ∃ (d : ℕ → ℕ) (f : Finset V → ℕ),
      (∀ A, f A < 512) ∧ (∀ A ⊆ U, width (f A) = A.card) ∧
      (∀ a < 512, ∃ A ⊆ U, f A = a) ∧
      (∀ A B, f (A ∪ B) = f A ||| f B) ∧
      (∀ A ⊆ U, ∀ B ⊆ U, f A = f B → A = B) ∧
      (∀ A B, f (A ∩ B) = f A &&& f B) ∧
      X.card + blockPrefix d X.card + 2*(sevenOmissionMatching E X).card ≤ 9 ∧
      (∀ i : Fin X.card,
        d i.val = (sevenOmissionLeaves E U X (mark i).val).card) ∧
      (∀ i : Fin X.card, f {(mark i).val} = bits (nineInterval i.val 1)) ∧
      (∀ i : Fin X.card, f (sevenOmissionLeaves E U X (mark i).val) =
        bits (nineInterval (X.card+blockPrefix d i.val) (d i.val))) ∧
      (∀ i : Fin (sevenOmissionMatching E X).card, f (edge i).val =
        bits (nineInterval (X.card+blockPrefix d X.card+2*i.val) 2)) := by
  classical
  let o := X.card
  let M := sevenOmissionMatching E X
  let r := M.card
  let m : Fin o ≃ X := (X.equivFinOfCardEq rfl).symm
  let t : Fin r ≃ M := (M.equivFinOfCardEq rfl).symm
  let d (i : ℕ) : ℕ := if h : i < o then (sevenOmissionLeaves E U X (m ⟨i,h⟩).val).card else 0
  let A (i : Fin (o+o+r)) : Finset V :=
    if h : i.val < o then {(m ⟨i.val,h⟩).val}
    else if g : i.val < o+o then sevenOmissionLeaves E U X (m ⟨i.val-o,by omega⟩).val
    else (t ⟨i.val-(o+o),by have := i.isLt; omega⟩).val
  have sub (i : Fin (o+o+r)) : A i ⊆ U := by
    unfold A
    split
    · exact singleton_subset_iff.mpr (xu (m _).property)
    split
    · exact (filter_subset _ _).trans sdiff_subset
    · exact eSub _ (mem_filter.mp (t _).property).1
  have ds (i : Fin (o+o+r)) : sevenPackedSizes o d i.val = (A i).card := by
    unfold A sevenPackedSizes
    split <;> rename_i h
    · simp
    split <;> rename_i g
    · exact dif_pos (show i.val-o<o by omega)
    · exact (eSize _ (mem_filter.mp (t _).property).1).symm
  have dis (i j : Fin (o+o+r)) (hne : i ≠ j) : Disjoint (A i) (A j) := by
    have hv : i.val ≠ j.val := fun e => hne (Fin.ext e)
    have aux (a b : Fin (o+o+r)) (lt : a.val < b.val) : Disjoint (A a) (A b) := by
      by_cases am : a.val < o
      · rw [show A a = {(m ⟨a.val,am⟩).val} from dif_pos am]
        by_cases bm : b.val < o
        · rw [show A b = {(m ⟨b.val,bm⟩).val} from dif_pos bm]
          apply Finset.disjoint_left.mpr
          intro x hx hy
          have e := (mem_singleton.mp hx).symm.trans (mem_singleton.mp hy)
          have eq := m.injective (Subtype.ext e)
          exact (Nat.ne_of_lt lt) (congrArg (fun x : Fin o => x.val) eq)
        rw [show A b = _ from dif_neg bm]
        split <;> rename_i h
        · apply Finset.disjoint_left.mpr
          intro x hx hy
          have hX : x ∈ X := (mem_singleton.mp hx).symm ▸ (m _).property
          exact (mem_sdiff.mp (mem_filter.mp hy).1).2 hX
        · apply Finset.disjoint_left.mpr
          intro x hx hy
          have hX : x ∈ X := (mem_singleton.mp hx).symm ▸ (m _).property
          exact Finset.disjoint_left.mp (mem_filter.mp (t _).property).2 hy hX
      have bm : ¬ b.val < o := by omega
      rw [show A a = _ from dif_neg am,show A b = _ from dif_neg bm]
      by_cases ag : a.val < o+o
      · rw [dif_pos ag]
        by_cases bg : b.val < o+o
        · rw [dif_pos bg]
          apply sevenOmissionLeaves_disjoint E U X eInter (m _).property (m _).property
          intro e
          have eq := m.injective (Subtype.ext e)
          have val := congrArg Fin.val eq
          change a.val-o = b.val-o at val
          omega
        · rw [dif_neg bg]
          exact sevenOmissionLeaves_matching_disjoint E U X eInter (m _).property (t _).property
      have bg : ¬ b.val < o+o := by omega
      rw [dif_neg ag,dif_neg bg]
      apply sevenOmissionMatching_disjoint E X eInter (t _).property (t _).property
      intro e
      have eq := t.injective (Subtype.ext e)
      have val := congrArg Fin.val eq
      change a.val-(o+o) = b.val-(o+o) at val
      omega
    rcases (show i.val < j.val ∨ j.val < i.val by omega) with h|h
    · exact aux _ _ h
    · exact (aux _ _ h).symm
  obtain ⟨cap,f,lim,rank,surj,join,inj,inter,enc⟩ :=
    encode_nine_interval_blocks U hU A (sevenPackedSizes o d) sub dis ds
  rw [sevenPackedPrefix_match] at cap
  refine ⟨m,t,d,f,lim,rank,surj,join,inj,inter,cap,fun i => dif_pos i.isLt,?_,?_,?_⟩
  · intro i
    have q := enc ⟨i.val,by have := i.isLt; omega⟩
    change f (A ⟨i.val,_⟩) = bits (nineInterval (blockPrefix (sevenPackedSizes o d) i.val)
      (sevenPackedSizes o d i.val)) at q
    rw [sevenPackedPrefix_first _ _ _ i.isLt.le,sevenPackedSize_small _ _ _ i.isLt] at q
    have hi : i.val < o := i.isLt
    simpa only [A,dif_pos hi] using q
  · intro i
    have h₁ : ¬o+i.val<o := by omega
    have h₂ : o+i.val<o+o := by have := i.isLt; omega
    have q := enc ⟨o+i.val,by have := i.isLt; omega⟩
    change f (A ⟨o+i.val,_⟩) = bits (nineInterval (blockPrefix (sevenPackedSizes o d) (o+i.val))
      (sevenPackedSizes o d (o+i.val))) at q
    rw [sevenPackedPrefix_leaf _ _ _ i.isLt.le,sevenPackedSize_leaf _ _ _ i.isLt] at q
    simpa only [A,dif_neg h₁,dif_pos h₂,Nat.add_sub_cancel_left] using q
  · intro i
    have h₁ : ¬o+o+i.val<o := by omega
    have h₂ : ¬o+o+i.val<o+o := by omega
    have q := enc ⟨o+o+i.val,by have h : i.val < r := i.isLt; omega⟩
    change f (A ⟨o+o+i.val,_⟩) = bits (nineInterval (blockPrefix (sevenPackedSizes o d) (o+o+i.val))
      (sevenPackedSizes o d (o+o+i.val))) at q
    rw [sevenPackedPrefix_match,sevenPackedSize_match] at q
    simpa only [A,dif_neg h₁,dif_neg h₂,Nat.add_sub_cancel_left] using q

#print axioms encode_nine_omission_graph_blocks
end UnionClosedBoundary
