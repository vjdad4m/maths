import CardinalityEightTwoSevenDenseBoard
import CardinalityEightEncodeTwoSeven

namespace UnionClosedBoundary
open Finset EightOneSeven
open EightTwoSeven
variable {V : Type*} [DecidableEq V]

private theorem widthBound {a : ℕ} (ha : a < 256) : width a ≤ 8 := by
  rw [show width a = (bitset a).card from width_agrees ⟨_,ha⟩]
  simpa using card_le_univ (bitset a)

private theorem widthTop {a : ℕ} (ha : a < 256) (h : width a = 8) : a = 255 := by
  have hh : ∀ a ∈ List.range 256, width a = 8 → a = 255 := by decide +kernel
  exact hh _ (List.mem_range.mpr ha) h

/-- Two seven-sets keep the quartics sparse, or force all of them into a
single six-set once at least eleven quartics occur. -/
theorem eight_two_seven_dense_quartic_profiles
    (F : Finset (Finset V)) (U : Finset V) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (he : (F.filter (fun A => A.card = 7)).card = 2) :
    let q := (F.filter (fun A => A.card = 4)).card
    let s := (F.filter (fun A => A.card = 6)).card
    (s = 1 → 11 ≤ q → ∃ D ∈ F, D.card = 6 ∧ ∀ A ∈ F, A.card = 4 → A ⊆ D) ∧
    (s = 2 → q ≤ 15) ∧ (s = 3 → q ≤ 24) := by
  classical
  obtain ⟨enc,henc,rank,join,inj,seven⟩ := encode_two_seven_family F U hU hsub he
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
  have allow (a : ℕ) (ha : a ∈ M) : allows S a := by
    have h := widthBound (hlim a ha)
    by_cases hlo : width a ≤ 5
    · exact Or.inl hlo
    by_cases h6 : width a = 6
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨ha,h6⟩))
    by_cases h7 : width a = 7
    · obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
      rcases seven A hA ((rank A hA).symm.trans h7) with h|h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    exact Or.inr (Or.inr (Or.inr (Or.inr (widthTop (hlim a ha) (by omega)))))
  have adj (a : ℕ) (ha : a ∈ M) (b : ℕ) (hb : b ∈ M) : good S a b = true :=
    decide_eq_true_eq.mpr (allow _ (hJoin a ha b hb))
  have qboard (a : ℕ) (ha : a ∈ Q) : a ∈ board S 4 := by
    obtain ⟨hM,h4⟩ := mem_filter.mp ha
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (hlim a hM),?_⟩
    simp only [h4,beq_self_eq_true,Bool.true_and,decide_eq_true_eq]
    exact fun b hb => allow _ (hJoin a hM b (mem_filter.mp hb).1)
  have hsM : S ⊆ sixMasks := by
    intro a ha
    obtain ⟨hM,h6⟩ := mem_filter.mp ha
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr (hlim a hM),by simp [h6]⟩)
  have hv : sexticPairValid S :=
    fun a ha b hb => allow _ (hJoin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1)
  have len : (board S 4).length ≤ 256 := (List.length_filter_le ..).trans_eq List.length_range
  have hq : Q.card = (F.filter (fun A => A.card = 4)).card := cnt 4
  have hs : S.card = (F.filter (fun A => A.card = 6)).card := cnt 6
  refine ⟨?_,?_,?_⟩
  · intro hs1 hq11
    have hs1' : S.card = 1 := hs.trans hs1
    obtain ⟨d,hd⟩ := card_eq_one.mp hs1'
    have hdS : d ∈ S := by rw [hd]; exact mem_singleton_self _
    obtain ⟨hmD,hrD⟩ := mem_filter.mp hdS
    obtain ⟨D,hD,ed⟩ := mem_image.mp hmD
    refine ⟨D,hD,(rank _ hD).symm.trans (ed.symm ▸ hrD),?_⟩
    intro A hA hA4
    by_contra hn
    let a := enc A
    have ha : a ∈ Q := mem_filter.mpr ⟨mem_image.mpr ⟨A,hA,rfl⟩,(rank _ hA).trans hA4⟩
    have hnot : a ||| d ≠ d := fun h => hn (by
      have rr : enc (A ∪ D) = enc D := by
        rw [join,ed]
        exact h
      have uu : A ∪ D = D := inj _ (union_subset (hsub _ hA) (hsub _ hD)) _ (hsub _ hD) rr
      exact uu ▸ subset_union_left)
    have hb : a ∈ board {d} 4 := by rw [← hd]; exact qboard a ha
    have hc := anyOutside d (hsM hdS) a hb hnot
    have hf : (outsideNeighbors d a).length ≤ 256 := by
      apply (List.length_filter_le ..).trans
      rwa [← hd]
    have hsuf (x : ℕ) (hx : x ∈ Q.erase a) : x ∈ outsideNeighbors d a := by
      obtain ⟨hxne,hxq⟩ := mem_erase.mp hx
      apply List.mem_filter.mpr
      refine ⟨?_,?_⟩
      · rw [← hd]
        exact qboard x hxq
      · have ha' := adj a (mem_filter.mp ha).1 x (mem_filter.mp hxq).1
        simp [hxne,← hd,ha']
    have her : 10 ≤ (Q.erase a).card := by rw [card_erase_of_mem ha]; omega
    have hg (x : ℕ) (hx : x ∈ Q.erase a) (y : ℕ) (hy : y ∈ Q.erase a)
        (_ : x ≠ y) : good {d} x y = true := by
      rw [← hd]
      exact adj x (mem_filter.mp (mem_erase.mp hx).2).1 y (mem_filter.mp (mem_erase.mp hy).2).1
    have ht := searchClique_complete (good {d}) 256 10 (outsideNeighbors d a) hf _ hsuf her hg
    change searchClique (good {d}) 256 10 (outsideNeighbors d a) = false at hc
    rw [hc] at ht
    contradiction
  · intro hs2
    have hcheck := twoProfiles S hsM (hs.trans hs2) hv
    by_contra! h
    have hcc := searchClique_complete (good S) 256 16 (board S 4) len Q qboard (by omega)
      (fun a ha b hb _ => adj a (mem_filter.mp ha).1 b (mem_filter.mp hb).1)
    change searchClique (good S) 256 16 (board S 4) = false at hcheck
    rw [hcheck] at hcc
    contradiction
  · intro hs3
    have hcheck := threeProfiles S Q hsM (hs.trans hs3) hv qboard
      (fun a ha b hb _ => adj a (mem_filter.mp ha).1 b (mem_filter.mp hb).1)
    exact hq ▸ hcheck

#print axioms eight_two_seven_dense_quartic_profiles
end UnionClosedBoundary
