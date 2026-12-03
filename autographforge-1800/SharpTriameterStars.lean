import TriangleFreeTriameter
import Mathlib.Tactic.FinCases

/-! Sharpness at maximum degree one, two, and three. -/
namespace TriangleFreeTriameter
open SimpleGraph Finset

def star (n : ℕ) : SimpleGraph (Fin (n+1)) where
  Adj x y := (x=0 ∧ y≠0) ∨ (y=0 ∧ x≠0)
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨fun _ h=>h.elim (fun h=>h.2 h.1) (fun h=>h.2 h.1)⟩

instance (n : ℕ) : DecidableRel (star n).Adj :=
  fun _ _=> inferInstanceAs (Decidable (_ ∨ _))

private def central_path {n : ℕ} (x : Fin (n+1)) : (star n).Walk x 0 := by
  by_cases h : x=0
  · subst x
    exact .nil
  · exact .cons (Or.inr ⟨rfl,h⟩) .nil

theorem star_connected (n : ℕ) : (star n).Connected :=
  ⟨fun x y=>⟨(central_path x).append (central_path y).reverse⟩⟩

theorem star_triangle_free (n : ℕ) :
    ∀ x y z,(star n).Adj x y→(star n).Adj x z→¬(star n).Adj y z := by
  intro x y z xy xz yz
  change ((x=0 ∧ y≠0) ∨ (y=0 ∧ x≠0)) at xy
  change ((x=0 ∧ z≠0) ∨ (z=0 ∧ x≠0)) at xz
  change ((y=0 ∧ z≠0) ∨ (z=0 ∧ y≠0)) at yz
  tauto

private theorem star_dist_le_two {n : ℕ} (x y : Fin (n+1)) : (star n).dist x y≤2 := by
  by_cases x0 : x=0
  · subst x
    by_cases y0 : y=0
    · subst y; simp
    · rw [dist_eq_one_iff_adj.mpr (show (star n).Adj 0 y from Or.inl ⟨rfl,y0⟩)]
      decide
  by_cases y0 : y=0
  · subst y
    rw [dist_eq_one_iff_adj.mpr (show (star n).Adj x 0 from Or.inr ⟨rfl,x0⟩)]
    decide
  let w : (star n).Walk x y := .cons (Or.inr ⟨rfl,x0⟩) (.cons (Or.inl ⟨rfl,y0⟩) .nil)
  exact (star n).dist_le w

theorem star_maxDegree (n : ℕ) : (star n).maxDegree=n := by
  have d0 : (star n).degree 0=n := by
    have eq : (star n).neighborFinset 0=(univ : Finset (Fin (n+1))).erase 0 := by
      ext x
      rw [(star n).mem_neighborFinset]
      simp [star]
    change ((star n).neighborFinset 0).card=n
    rw [eq,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  apply le_antisymm
  · apply maxDegree_le_of_forall_degree_le
    intro x
    have h := (star n).degree_lt_card_verts x
    simpa using Nat.le_of_lt_succ (by simpa using h : (star n).degree x<n+1)
  · nth_rw 1 [←d0]
    exact (star n).degree_le_maxDegree _

theorem star_one_triameter : triameter (star 1)=0 := by
  apply le_antisymm _ (Nat.zero_le _)
  apply Finset.sup_le
  intro x _
  apply Finset.sup_le
  intro y hy
  apply Finset.sup_le
  intro z hz
  have ne1 : x≠y := (mem_erase.mp hy).1.symm
  have ne2 : x≠z := (mem_erase.mp (mem_erase.mp hz).2).1.symm
  have ne3 : y≠z := (mem_erase.mp hz).1.symm
  exact (show False by fin_cases x <;> fin_cases y <;> fin_cases z <;> contradiction).elim

theorem star_two_triameter : triameter (star 2)=4 := by
  apply le_antisymm _ (four_of_degree_two (star 2) 0 (by decide) (star_triangle_free 2))
  apply Finset.sup_le
  intro x _
  apply Finset.sup_le
  intro y hy
  apply Finset.sup_le
  intro z hz
  have ne1 : x≠y := (mem_erase.mp hy).1.symm
  have ne2 : x≠z := (mem_erase.mp (mem_erase.mp hz).2).1.symm
  have ne3 : y≠z := (mem_erase.mp hz).1.symm
  have one0 : x=0 ∨ y=0 ∨ z=0 := by
    fin_cases x <;> fin_cases y <;> fin_cases z <;> first | contradiction | decide
  rcases one0 with rfl|rfl|rfl
  · rw [dist_eq_one_iff_adj.mpr (show (star 2).Adj 0 y from Or.inl ⟨rfl,ne1.symm⟩),
      dist_eq_one_iff_adj.mpr (show (star 2).Adj 0 z from Or.inl ⟨rfl,ne2.symm⟩)]
    have h := star_dist_le_two y z
    omega
  · rw [dist_eq_one_iff_adj.mpr (show (star 2).Adj x 0 from Or.inr ⟨rfl,ne1⟩),
      dist_eq_one_iff_adj.mpr (show (star 2).Adj 0 z from Or.inl ⟨rfl,ne3.symm⟩)]
    have h := star_dist_le_two x z
    omega
  · rw [dist_eq_one_iff_adj.mpr (show (star 2).Adj y 0 from Or.inr ⟨rfl,ne3⟩),
      dist_eq_one_iff_adj.mpr (show (star 2).Adj x 0 from Or.inr ⟨rfl,ne2⟩)]
    have h := star_dist_le_two x y
    omega

theorem star_three_triameter : triameter (star 3)=6 := by
  apply le_antisymm _ (six_of_degree_three (star 3) 0 (by decide) (star_triangle_free 3))
  apply Finset.sup_le
  intro x _
  apply Finset.sup_le
  intro y _
  apply Finset.sup_le
  intro z _
  have h₁ := star_dist_le_two x y
  have h₂ := star_dist_le_two y z
  have h₃ := star_dist_le_two x z
  omega

#print axioms star_one_triameter
#print axioms star_two_triameter
#print axioms star_three_triameter
#print axioms star_maxDegree
end TriangleFreeTriameter
