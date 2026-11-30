import CardinalityNineWeightedBoard

namespace UnionClosedBoundary.NineMask
open Finset

def acceptable (H : List ℕ) (exact : Bool) (a : ℕ) : Bool :=
  decide (width a ≤ 5) || (width a == 6 && !exact) || H.contains a

/-- Include the pair's union and all its further unions with known members. -/
def profileCompatible (H : List ℕ) (exact : Bool) (a b : ℕ) : Bool :=
  (0 :: H).all fun h => acceptable H exact ((a ||| b) ||| h)

def negativeCandidates (H : List ℕ) (exact tri : Bool) (q : ℕ) : List ℕ :=
  (List.range 512).filter fun a =>
    decide (3 ≤ width a) && (tri || !(width a == 3)) && !(H.contains a) &&
      decide (maskScore q a < 0) && profileCompatible H exact a 0

def separated (H : List ℕ) (exact : Bool) (l : List ℕ) : Bool :=
  l.all fun a => l.all fun b => a == b || !(profileCompatible H exact a b)

def certificate (H : List ℕ) (exact tri : Bool) (q : ℕ) (L : List (List ℕ)) : Prop :=
  q < 512 ∧ H.Nodup ∧
  (negativeCandidates H exact tri q).all (fun a => L.flatten.contains a) = true ∧
  L.all (separated H exact) = true ∧
  (groupsDebit (debit q) L : ℤ) < (H.map (maskScore q)).sum

instance (H : List ℕ) (exact tri : Bool) (q : ℕ) (L : List (List ℕ)) :
    Decidable (certificate H exact tri q L) := by unfold certificate; infer_instance

/-- Singleton buckets are the raw score bound, with no compatibility discount. -/
def rawGroups (H : List ℕ) (exact tri : Bool) (q : ℕ) : List (List ℕ) :=
  (negativeCandidates H exact tri q).map (fun a => [a])

theorem rawCertificate (H : List ℕ) (exact tri : Bool) (q : ℕ)
    (hq : q < 512) (hn : H.Nodup)
    (pos : (groupsDebit (debit q) (rawGroups H exact tri q) : ℤ) <
      (H.map (maskScore q)).sum) :
    certificate H exact tri q (rawGroups H exact tri q) := by
  refine ⟨hq,hn,?_,?_,pos⟩
  · apply List.all_eq_true.mpr
    intro a ha
    apply List.contains_iff_mem.mpr
    apply List.mem_flatten.mpr
    exact ⟨[a],List.mem_map.mpr ⟨a,ha,rfl⟩,List.mem_cons_self ..⟩
  · apply List.all_eq_true.mpr
    intro l hl
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hl
    simp [separated]

variable {V : Type*} [DecidableEq V]

theorem noEightCertificate_sound
    (F : Finset (Finset V)) (U : Finset V) (enc : Finset V → ℕ)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hn8 : ∀ A ∈ F, A.card ≠ 8) (hU : U.card = 9)
    (lim : ∀ A, enc A < 512) (rank : ∀ A ⊆ U, width (enc A) = A.card)
    (surj : ∀ x < 512, ∃ A ⊆ U, enc A = x)
    (join : ∀ A B, enc (A ∪ B) = enc A ||| enc B)
    (inj : ∀ A ⊆ U, ∀ B ⊆ U, enc A = enc B → A = B)
    (H : List ℕ) (exact tri : Bool) (q : ℕ) (L : List (List ℕ))
    (high : ∀ A ∈ F, (A.card = 6 ∧ exact = true) ∨ A.card = 7 ∨ A.card = 9 → enc A ∈ H)
    (htri : ∀ A ∈ F, tri = false → A.card ≠ 3)
    (hknown : H.toFinset ⊆ F.image enc)
    (cert : certificate H exact tri q L) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  obtain ⟨ql,nodup,cover,sep,pos⟩ := cert
  obtain ⟨Q,hQ,hq⟩ := surj q ql
  have accept (A : Finset V) (hA : A ∈ F) : acceptable H exact (enc A) = true := by
    have ra := rank _ (hsub _ hA)
    have b := card_le_card (hsub _ hA)
    rw [hU] at b
    by_cases h : A.card ≤ 5
    · simp [acceptable,ra,h]
    by_cases h6 : A.card = 6
    · cases he : exact
      · simp [acceptable,ra,h6]
      · simp [acceptable,ra,h6,high _ hA (Or.inl ⟨h6,he⟩)]
    have hx : A.card = 7 ∨ A.card = 9 := by have := hn8 _ hA; omega
    simp [acceptable,high _ hA (Or.inr hx)]
  have comp (A : Finset V) (hA : A ∈ F) (B : Finset V) (hB : B ∈ F) :
      profileCompatible H exact (enc A) (enc B) = true := by
    apply List.all_eq_true.mpr
    intro h hh
    rcases List.mem_cons.mp hh with rfl|hh
    · simpa [← join] using accept _ (hu _ hA _ hB)
    · obtain ⟨C,hC,rfl⟩ := mem_image.mp (hknown (List.mem_toFinset.mpr hh))
      rw [← join,← join]
      exact accept _ (hu _ (hu _ hA _ hB) _ hC)
  refine cardinalityWeighted_nine_weighted_board F U Q enc hQ hsub rank join inj H L nodup
    hknown ?_ ?_ (by rwa [hq])
  · intro A hA nh ne neg
    have widthA := rank _ (hsub _ hA)
    have hcmp : profileCompatible H exact (enc A) 0 = true := by
      simpa [profileCompatible] using comp A hA A hA
    have triA : (tri || !(width (enc A) == 3)) = true := by
      cases he : tri
      · simp [widthA,htri A hA he]
      · rfl
    have hh : enc A ∈ negativeCandidates H exact tri q := by
      unfold negativeCandidates
      apply List.mem_filter.mpr
      exact ⟨List.mem_range.mpr (lim A),by
        rw [triA]
        simp [widthA,hmin A hA ne,nh,← hq,neg,hcmp]⟩
    exact List.contains_iff_mem.mp (List.all_eq_true.mp cover _ hh)
  · intro l hl A hA ha B hB hb
    have ch := List.all_eq_true.mp sep _ hl
    have ca := List.all_eq_true.mp (List.all_eq_true.mp ch _ ha) _ hb
    simpa [comp A hA B hB] using ca

#print axioms noEightCertificate_sound
end UnionClosedBoundary.NineMask
