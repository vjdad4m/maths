import CardinalityNineMaskRewire

namespace UnionClosedBoundary.NineMask
open Finset

abbrev PackedWitness := ℕ × List (List ℕ)
structure PackedBoardData where
  plain : Option PackedWitness
  anchors : List (ℕ × PackedWitness)
  relabel : List MaskRewire

def packedAnchorCandidate (H : List ℕ) (a : ℕ) : Bool :=
  (width a == 5) && genericCompatible H (septNoSixAllow H) a 0

def packedAnchorCandidates (H : List ℕ) : List ℕ :=
  (List.range 512).filter (packedAnchorCandidate H)

def packedAnchorCoverage (H : List ℕ) (w : PackedBoardData) : Prop :=
  (∀ p ∈ w.relabel, rewireFits H H p) ∧
  (∀ e ∈ w.anchors, profileCertificate (e.1 :: H) (septNoSixAllow (e.1 :: H)) true e.2.1 e.2.2) ∧
  (∀ a ∈ packedAnchorCandidates H,
    w.relabel.any (fun p => (w.anchors.map Prod.fst).contains (rewireMask p a)) = true)

instance (H : List ℕ) (w : PackedBoardData) : Decidable (packedAnchorCoverage H w) := by
  unfold packedAnchorCoverage
  infer_instance

def packedBoardValid (H : List ℕ) (w : PackedBoardData) : Prop :=
  match w.plain with
  | some (q,g) => profileCertificate H (septNoSixAllow H) true q g
  | none => packedAnchorCoverage H w

instance (H : List ℕ) (w : PackedBoardData) : Decidable (packedBoardValid H w) := by
  unfold packedBoardValid
  split
  · infer_instance
  · infer_instance

/-- It suffices to certify one anchor per checked orbit of compatible five-sets. -/
theorem solve_packedBoard {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (U P : Finset V) (pF : P ∈ F) (p5 : P.card = 5)
    (f : Finset V → ℕ)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card) (no6 : ∀ A ∈ F, A.card ≠ 6)
    (lim : ∀ A, f A < 512) (rank : ∀ A ⊆ U, width (f A) = A.card)
    (sur : ∀ a < 512, ∃ A ⊆ U, f A = a)
    (join : ∀ A B, f (A ∪ B) = f A ||| f B)
    (inj : ∀ A ⊆ U, ∀ B ⊆ U, f A = f B → A = B)
    (H : List ℕ) (w : PackedBoardData) (good : packedBoardValid H w)
    (high : ∀ a, a ∈ H ↔ a ∈ (F.filter (fun A => 7 ≤ A.card)).image f) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  classical
  have known (f : Finset V → ℕ) (high : ∀ a, a ∈ H ↔ a ∈ (F.filter (fun A => 7 ≤ A.card)).image f) :
      H.toFinset ⊆ F.image f := by
    intro a ha
    obtain ⟨A,af,rfl⟩ := mem_image.mp ((high _).mp (List.mem_toFinset.mp ha))
    exact mem_image_of_mem _ (mem_filter.mp af).1
  have accept (f : Finset V → ℕ) (H' : List ℕ)
      (rank : ∀ A ⊆ U, width (f A) = A.card)
      (high : ∀ a, a ∈ H ↔ a ∈ (F.filter (fun A => 7 ≤ A.card)).image f)
      (inc : ∀ a ∈ H, a ∈ H') (A : Finset V) (aF : A ∈ F) :
      septNoSixAllow H' (f A) = true := by
    by_cases big : 7 ≤ A.card
    · have t := (high _).mpr (mem_image_of_mem f (mem_filter.mpr ⟨aF,big⟩))
      simp [septNoSixAllow,inc _ t]
    · have t := no6 _ aF
      have h : A.card ≤ 5 := by omega
      simp [septNoSixAllow,rank _ (hsub _ aF),h]
  cases p : w.plain with
  | some c =>
    exact profileCertificate_sound F U f hsub hu hmin lim rank sur join inj H (septNoSixAllow H) true
      c.1 c.2 (accept f H rank high (fun _ h => h)) (by simp) (known f high)
      (by simpa only [packedBoardValid,p] using good)
  | none =>
    have h : packedAnchorCoverage H w := by simpa [packedBoardValid,p] using good
    have comp : genericCompatible H (septNoSixAllow H) (f P) 0 = true := by
      apply List.all_eq_true.mpr
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · simpa using accept f H rank high (fun _ h => h) P pF
      · obtain ⟨A,af,rfl⟩ := mem_image.mp (known f high (List.mem_toFinset.mpr ha))
        simpa only [Nat.or_zero,← join] using accept f H rank high (fun _ h => h) _ (hu _ pF _ af)
    have cp : f P ∈ packedAnchorCandidates H := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_range.mpr (lim _),by simp [packedAnchorCandidate,rank _ (hsub _ pF),p5,comp]⟩
    obtain ⟨p',pp,c⟩ := List.any_eq_true.mp (h.2.2 _ cp)
    obtain ⟨z,zW,ze⟩ := List.mem_map.mp (List.contains_iff_mem.mp c)
    have ⟨l,r,s,j,i,hg⟩ := rewire_encoding F U f p' H H (h.1 _ pp) lim rank sur join inj high
    let g := rewireMask p' ∘ f
    have fZ : g P = z.1 := ze.symm
    have kZ : (z.1 :: H).toFinset ⊆ F.image g := by
      intro a ha
      rcases List.mem_cons.mp (List.mem_toFinset.mp ha) with e|ha
      · rw [e,← fZ]; exact mem_image_of_mem _ pF
      · exact known g hg (List.mem_toFinset.mpr ha)
    exact profileCertificate_sound F U g hsub hu hmin l r s j i (z.1::H) (septNoSixAllow (z.1::H)) true
      z.2.1 z.2.2 (accept g _ r hg (fun _ t => List.mem_cons_of_mem _ t)) (by simp) kZ (h.2.1 _ zW)

#print axioms solve_packedBoard
end UnionClosedBoundary.NineMask
