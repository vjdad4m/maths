import CardinalityEightThreeSevenQuarticOutBoard
import CardinalityEightEncodeThreeSeven

namespace UnionClosedBoundary
open Finset EightOneSeven
open EightTwoSeven EightThreeSeven
variable {V : Type*} [DecidableEq V]

private theorem widthBound {a : ℕ} (ha : a < 256) : width a ≤ 8 := by
  rw [show width a = (bitset a).card from width_agrees ⟨_,ha⟩]
  simpa using card_le_univ (bitset a)

private theorem widthTop {a : ℕ} (ha : a < 256) (h : width a = 8) : a = 255 := by
  have hh : ∀ a ∈ List.range 256, width a = 8 → a = 255 := by decide +kernel
  exact hh _ (List.mem_range.mpr ha) h

/-- With three seven-sets and one sextic, at most fifteen quartics are possible. -/
theorem eight_three_sevens_one_six_sharp_quartic_cap
    (F : Finset (Finset V)) (U : Finset V) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (he : (F.filter (fun A => A.card = 7)).card = 3)
    (hs : (F.filter (fun A => A.card = 6)).card = 1) :
    (F.filter (fun A => A.card = 4)).card ≤ 15 := by
  classical
  obtain ⟨enc,henc,rank,join,inj,seven⟩ := encode_three_seven_family F U hU hsub he
  let M := F.image enc
  let S := M.filter (fun a => width a = 6)
  let Q := M.filter (fun a => width a = 4)
  have cnt (r : ℕ) :
      (M.filter (fun a => width a = r)).card = (F.filter (fun X => X.card = r)).card := by
    have eqf : M.filter (fun a => width a = r) = (F.filter (fun X => X.card = r)).image enc := by
      ext a
      simp only [M,mem_filter,mem_image]
      constructor
      · rintro ⟨⟨X,hX,rfl⟩,hr⟩
        exact ⟨X,⟨hX,(rank X hX).symm.trans hr⟩,rfl⟩
      · rintro ⟨X,⟨hX,hr⟩,rfl⟩
        exact ⟨⟨X,hX,rfl⟩,(rank X hX).trans hr⟩
    rw [eqf,card_image_of_injOn (fun A ha B hb e =>
      inj A (hsub A (mem_filter.mp ha).1) B (hsub B (mem_filter.mp hb).1) e)]
  have hlim (a : ℕ) (ha : a ∈ M) : a < 256 := by
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
    exact henc A hA
  have hJoin (a : ℕ) (ha : a ∈ M) (b : ℕ) (hb : b ∈ M) : a ||| b ∈ M := by
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨A ∪ B,hu A hA B hB,join A B⟩
  have hs1 : S.card = 1 := (cnt 6).trans hs
  obtain ⟨d,hd⟩ := card_eq_one.mp hs1
  obtain ⟨hdM,hd6⟩ := mem_filter.mp (show d ∈ S by rw [hd]; exact mem_singleton_self _)
  have hds : d ∈ sixMasks := List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨List.mem_range.mpr (hlim d hdM),by simp [hd6]⟩)
  have allow (a : ℕ) (ha : a ∈ M) : EightThreeSeven.allows d a := by
    have h := widthBound (hlim a ha)
    by_cases hlo : width a ≤ 5
    · exact Or.inl hlo
    by_cases h6 : width a = 6
    · have hm : a ∈ S := mem_filter.mpr ⟨ha,h6⟩
      rw [hd,mem_singleton] at hm
      exact Or.inr (Or.inl hm)
    by_cases h7 : width a = 7
    · obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
      rcases seven A hA ((rank A hA).symm.trans h7) with h|h|h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (widthTop (hlim a ha) (by omega))))))
  have adj (a : ℕ) (ha : a ∈ M) (b : ℕ) (hb : b ∈ M) : good3 d a b = true :=
    decide_eq_true_eq.mpr (allow _ (hJoin a ha b hb))
  have hq (a : ℕ) (ha : a ∈ Q) : a ∈ board3 d := by
    obtain ⟨hM,h4⟩ := mem_filter.mp ha
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (hlim a hM),
      by simp [h4,adj a hM d hdM]⟩
  have hc : Q.card = (F.filter (fun A => A.card = 4)).card := cnt 4
  obtain ⟨D,hD,heD⟩ := mem_image.mp hdM
  have hD6 : D.card = 6 := (rank D hD).symm.trans (heD.symm ▸ hd6)
  by_cases H : ∀ A ∈ F, A.card = 4 → A ⊆ D
  · have h := card_le_card (show F.filter (fun A => A.card = 4) ⊆ D.powersetCard 4 from
        fun A ha => mem_powersetCard.mpr ⟨H A (mem_filter.mp ha).1 (mem_filter.mp ha).2,
          (mem_filter.mp ha).2⟩)
    rw [card_powersetCard,hD6] at h
    exact h
  push Not at H
  obtain ⟨A,hA,hA4,hAD⟩ := H
  let a := enc A
  have ha : a ∈ Q := mem_filter.mpr ⟨mem_image.mpr ⟨A,hA,rfl⟩,(rank A hA).trans hA4⟩
  have ho : a ||| d ≠ d := fun h => hAD (by
    have eq : enc (A ∪ D) = enc D := by rw [join,heD]; exact h
    have e' : A ∪ D = D := inj _ (union_subset (hsub A hA) (hsub D hD)) _ (hsub D hD) eq
    exact e' ▸ subset_union_left)
  have g (b : ℕ) (hb : b ∈ Q.erase a) : b ∈ around d a := by
    obtain ⟨hne,hbQ⟩ := mem_erase.mp hb
    exact List.mem_filter.mpr ⟨hq b hbQ,
      by simp [hne,adj a (mem_filter.mp ha).1 b (mem_filter.mp hbQ).1]⟩
  have hmax := pairCapacity_sound (good3 d) 256 (around d a) (Q.erase a) g
    (fun b hb c hc _ => adj b (mem_filter.mp (mem_erase.mp hb).2).1
      c (mem_filter.mp (mem_erase.mp hc).2).1)
  have hbound := hmax.trans (rooted_out_bound d hds a (hq a ha) ho)
  rw [card_erase_of_mem ha] at hbound
  omega

#print axioms eight_three_sevens_one_six_sharp_quartic_cap
end UnionClosedBoundary
