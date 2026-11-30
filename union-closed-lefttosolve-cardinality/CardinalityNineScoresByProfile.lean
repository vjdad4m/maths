import CardinalityNineWeightedBoard

namespace UnionClosedBoundary.NineMask
open Finset

/-- Include the pair's union and all its further unions with known members. -/
def genericCompatible (H : List ℕ) (allowed : ℕ → Bool) (a b : ℕ) : Bool :=
  (0 :: H).all fun h => allowed ((a ||| b) ||| h)

def genericNegatives (H : List ℕ) (allowed : ℕ → Bool) (tri : Bool) (q : ℕ) : List ℕ :=
  (List.range 512).filter fun a =>
    decide (3 ≤ width a) && (tri || !(width a == 3)) && !(H.contains a) &&
      decide (maskScore q a < 0) && genericCompatible H allowed a 0

def genericSeparated (H : List ℕ) (allowed : ℕ → Bool) (l : List ℕ) : Bool :=
  l.all fun a => l.all fun b => a == b || !(genericCompatible H allowed a b)

def profileCertificate (H : List ℕ) (allowed : ℕ → Bool) (tri : Bool) (q : ℕ) (L : List (List ℕ)) : Prop :=
  q < 512 ∧ H.Nodup ∧
  (genericNegatives H allowed tri q).all (fun a => L.flatten.contains a) = true ∧
  L.all (genericSeparated H allowed) = true ∧
  (groupsDebit (debit q) L : ℤ) < (H.map (maskScore q)).sum

instance (H : List ℕ) (allowed : ℕ → Bool) (tri : Bool) (q : ℕ) (L : List (List ℕ)) :
    Decidable (profileCertificate H allowed tri q L) := by unfold profileCertificate; infer_instance

variable {V : Type*} [DecidableEq V]

theorem profileCertificate_sound
    (F : Finset (Finset V)) (U : Finset V) (enc : Finset V → ℕ)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (lim : ∀ A, enc A < 512) (rank : ∀ A ⊆ U, width (enc A) = A.card)
    (surj : ∀ x < 512, ∃ A ⊆ U, enc A = x)
    (join : ∀ A B, enc (A ∪ B) = enc A ||| enc B)
    (inj : ∀ A ⊆ U, ∀ B ⊆ U, enc A = enc B → A = B)
    (H : List ℕ) (allowed : ℕ → Bool) (tri : Bool) (q : ℕ) (L : List (List ℕ))
    (accept : ∀ A ∈ F, allowed (enc A) = true)
    (htri : ∀ A ∈ F, tri = false → A.card ≠ 3)
    (hknown : H.toFinset ⊆ F.image enc)
    (cert : profileCertificate H allowed tri q L) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  obtain ⟨ql,nodup,cover,sep,pos⟩ := cert
  obtain ⟨Q,hQ,hq⟩ := surj q ql
  have comp (A : Finset V) (hA : A ∈ F) (B : Finset V) (hB : B ∈ F) :
      genericCompatible H allowed (enc A) (enc B) = true := by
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
    have hcmp : genericCompatible H allowed (enc A) 0 = true := by
      simpa [genericCompatible] using comp A hA A hA
    have triA : (tri || !(width (enc A) == 3)) = true := by
      cases he : tri
      · simp [widthA,htri A hA he]
      · rfl
    have hh : enc A ∈ genericNegatives H allowed tri q := by
      unfold genericNegatives
      apply List.mem_filter.mpr
      exact ⟨List.mem_range.mpr (lim A),by
        rw [triA]
        simp [widthA,hmin A hA ne,nh,← hq,neg,hcmp]⟩
    exact List.contains_iff_mem.mp (List.all_eq_true.mp cover _ hh)
  · intro l hl A hA ha B hB hb
    have ch := List.all_eq_true.mp sep _ hl
    have ca := List.all_eq_true.mp (List.all_eq_true.mp ch _ ha) _ hb
    simpa [comp A hA B hB] using ca

#print axioms profileCertificate_sound
end UnionClosedBoundary.NineMask
