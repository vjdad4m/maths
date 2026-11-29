import CardinalityEightOutsideSixTwins
import CardinalityInsideSixNoFiveCaps

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Four exterior quintics and no interior quintic make either twin
coordinate a winner. The family inside the six-set can impose at most
39 units of penalty, while the exterior members named here give 41. -/
theorem eight_twin_score_four_exterior_fives
    (F : Finset (Finset V)) (U C D B : Finset V) (x : V)
    (htop : U ∈ F) (hU : U.card = 8) (hcF : C ∈ F) (hc : C.card = 7)
    (hdF : D ∈ F) (hd : D.card = 6) (hxC : x ∉ C) (hxD : x ∈ D)
    (hbF : B ∈ F) (hb : B.card = 6) (hbD : B ≠ D)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (h7 : ∀ A ∈ F, A.card = 7 → A = C)
    (hin5 : ∀ A ∈ F, A ⊆ D → A.card ≠ 5)
    (hout5 : 4 ≤ (F.filter (fun A => U \ D ⊆ A ∧ A.card = 5)).card) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let K := U \ D
  obtain ⟨hK,htwin,_⟩ := eight_outside_six_twins F U C D x hU hcF hc hdF hd hxC hxD hsub hu h7
  change K.card = 2 at hK
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < K.card by omega)
  obtain ⟨hyU,hyD⟩ := mem_sdiff.mp hy
  have hyC : y ∈ C := by
    have hCD : ¬ C ⊆ D := fun h => by have h' := card_le_card h; omega
    exact ((htwin C hcF).resolve_left hCD) hy
  have hyB : y ∈ B := by
    have hBD : ¬ B ⊆ D := fun h => hbD (eq_of_subset_of_card_le h (by omega))
    exact ((htwin B hbF).resolve_left hBD) hy
  let N := F.filter (fun A => A ⊆ D)
  have hN : F.filter (fun A => y ∉ A) = N := by
    ext A
    simp only [mem_filter,N]
    constructor
    · rintro ⟨hA,hyA⟩
      exact ⟨hA,(htwin A hA).resolve_right (fun h => hyA (h hy))⟩
    · exact fun h => ⟨h.1,fun hyA => hyD (h.2 hyA)⟩
  let J := F.filter (fun A => K ⊆ A ∧ A.card = 5)
  let P := F.filter (fun A => y ∈ A)
  let L : Finset (Finset V) := {U,C,B}
  have hUC : U ≠ C := fun e => by rw [e,hc] at hU; omega
  have hUB : U ≠ B := fun e => by rw [e,hb] at hU; omega
  have hCB : C ≠ B := fun e => by rw [e,hb] at hc; omega
  have posSub : J ∪ L ⊆ P := by
    apply union_subset
    · intro A hA
      obtain ⟨ha,hk,_⟩ := mem_filter.mp hA
      exact mem_filter.mpr ⟨ha,hk hy⟩
    · intro A ha
      simp only [L,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl
      · exact mem_filter.mpr ⟨htop,hyU⟩
      · exact mem_filter.mpr ⟨hcF,hyC⟩
      · exact mem_filter.mpr ⟨hbF,hyB⟩
  have posDis : Disjoint J L := by
    apply disjoint_left.mpr
    intro A ha hl
    have h := (mem_filter.mp ha).2.2
    simp only [L,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl <;> omega
  have jscore : ∑ A ∈ J, A.card = J.card * 5 := by
    calc
      _ = ∑ _A ∈ J, 5 := sum_congr rfl (fun A ha => (mem_filter.mp ha).2.2)
      _ = _ := by simp
  have lscore : ∑ A ∈ L, A.card = 21 := by simp [L,hUC,hUB,hCB,hU,hc,hb]
  have hP : 41 ≤ ∑ A ∈ P, A.card := by
    have h := sum_le_sum_of_subset_of_nonneg (f := Finset.card) posSub (fun _ _ _ => Nat.zero_le _)
    rw [sum_union posDis,jscore,lscore] at h
    change 4 ≤ J.card at hout5
    omega
  let n (i : Nat) := (N.filter (fun A => A.card = i)).card
  obtain ⟨n3,n4⟩ := six_inside_no_five_triple_quad_caps F D hd hu hin5
  have neq (r : Nat) : (N.filter (fun A => A.card = r)) =
      F.filter (fun A => A ⊆ D ∧ A.card = r) := by ext A; simp [N,and_assoc]
  have nn3 : n 3 ≤ 4 := by dsimp only [n]; rw [neq]; exact n3
  have nn4 : n 4 ≤ 3 := by dsimp only [n]; rw [neq]; exact n4
  have nn0 : n 0 ≤ 1 := by
    apply card_le_one.mpr
    intro A hA B hB
    exact (card_eq_zero.mp (mem_filter.mp hA).2).trans (card_eq_zero.mp (mem_filter.mp hB).2).symm
  have nn6 : n 6 ≤ 1 := by
    apply card_le_one.mpr
    intro A hA B hB
    have same (A : Finset V) (ha : A ∈ N.filter (fun A => A.card = 6)) : A = D := by
      obtain ⟨hAf,hA6⟩ := mem_filter.mp ha
      exact eq_of_subset_of_card_le (mem_filter.mp hAf).2 (by omega)
    exact (same A hA).trans (same B hB).symm
  have nnscore : ∑ A ∈ N, (A.card + 1) ≤ 39 := by
    have ranks (A : Finset V) (hA : A ∈ N) :
        A.card + 1 = (if A.card = 0 then 1 else 0) + (if A.card = 3 then 4 else 0) +
          (if A.card = 4 then 5 else 0) + (if A.card = 6 then 7 else 0) := by
      obtain ⟨hF,hAD⟩ := mem_filter.mp hA
      have hmax := card_le_card hAD
      have hno := hin5 A hF hAD
      have hsmall : A.card = 0 ∨ 3 ≤ A.card := by
        by_cases he : A.Nonempty
        · exact Or.inr (hmin A hF he)
        · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he))
      rcases (show A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 6 by omega) with h|h|h|h <;>
        rw [h] <;> decide
    rw [sum_congr rfl ranks]
    simp only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
    change (n 0)*1 + (n 3)*4 + (n 4)*5 + (n 6)*7 ≤ 39
    omega
  refine ⟨y,?_⟩
  rw [hN]
  change ∑ A ∈ N, (A.card + 1) ≤ ∑ A ∈ P, A.card
  omega

#print axioms eight_twin_score_four_exterior_fives
end UnionClosedBoundary
