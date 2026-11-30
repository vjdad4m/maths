import CardinalityElevenOuterQuinticBudget

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

theorem eleven_outer_quartic_bounds
    (F : Finset (Finset V)) (U : Finset V) (u11 : U.card=11)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F) :
    let O := F.filter (fun A => A.card=4 ∧ ¬insideQuintic F A)
    O.card≤41 ∧ O.card*(O.card-19) ≤
      8*(F.filter (fun A => A.card=7)).card+14*(F.filter (fun A => A.card=8)).card := by
  classical
  let O := F.filter (fun A => A.card=4 ∧ ¬insideQuintic F A)
  have oF : O⊆F := filter_subset _ _
  have o4 (A : Finset V) (a : A∈O) := (mem_filter.mp a).2.1
  have can (A : Finset V) (aO : A∈O) (B : Finset V) (bO : B∈O) (ne : A≠B) :
      (A∩B).card≤2 := by
    have a4 := o4 A aO
    have b4 := o4 B bO
    have m : (A∩B).card<4 := by
      by_contra! k
      exact ne ((eq_of_subset_of_card_le (inter_subset_left : A∩B⊆A) (by omega)).symm.trans
        (eq_of_subset_of_card_le (inter_subset_right : A∩B⊆B) (by omega)))
    have t := card_union_add_card_inter A B
    by_contra! h
    exact (mem_filter.mp aO).2.2 ⟨A∪B,hu _ (oF aO) _ (oF bO),by omega,subset_union_left⟩
  have pk := quartic_packing_credit O U (fun A a => hsub A (oF a)) o4 can
  rw [u11,show Nat.choose 11 3=165 by decide] at pk
  change O.card≤41 ∧ _
  refine ⟨by omega,quartic_sharp_upper_unions_credit F O U oF u11 (fun A a => hsub A (oF a)) o4 can hu⟩

#print axioms eleven_outer_quartic_bounds
end UnionClosedBoundary
