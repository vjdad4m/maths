import CardinalityEightTwoSexticQuarticsBoard
import CardinalityEightSexticCoverage

namespace UnionClosedBoundary
open Finset EightOneSeven TwoSexticQuartics
variable {V : Type*} [DecidableEq V]

private theorem inverse :
    ∀ a : Fin 256, bits (bitset a.val) = a.val := by decide +kernel

private theorem bits_join (A B : Finset (Fin 8)) : bits (A ∪ B) = bits A ||| bits B := by
  have h := inverse ⟨_,Nat.or_lt_two_pow (n := 8) (bits_lt A) (bits_lt B)⟩
  simpa only [bitset_union,bitset_bits] using h

/-- If the eight-point family has exactly two sextics and at least eleven
triples, it has at most fifteen quartics. No seven-set hypothesis is needed. -/
theorem eight_exactly_two_sextics_quartic_cap (F : Finset (Finset V)) (U : Finset V)
    (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hs : (F.filter (fun A => A.card = 6)).card = 2)
    (ht : 11 ≤ (F.filter (fun A => A.card = 3)).card) :
    (F.filter (fun A => A.card = 4)).card ≤ 15 := by
  classical
  let S := F.filter (fun A => A.card = 6)
  let Q := F.filter (fun A => A.card = 4)
  change S.card = 2 at hs
  obtain ⟨D,E,hDE,hS⟩ := card_eq_two.mp hs
  have hd := mem_filter.mp (show D ∈ S from hS.symm ▸ mem_insert_self ..)
  have he := mem_filter.mp (show E ∈ S from hS.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  let p : U ≃ Fin 8 := U.equivFinOfCardEq hU
  let f (A : Finset V) : Finset (Fin 8) := (A.subtype (fun a => a ∈ U)).map p.toEmbedding
  let enc (A : Finset V) := bits (f A)
  have memf (a : U) (A : Finset V) : p a ∈ f A ↔ a.val ∈ A := by simp [f]
  have rank (A : Finset V) (hA : A ⊆ U) : width (enc A) = A.card := by
    rw [rank_bits,card_map,card_subtype,filter_eq_self.mpr hA]
  have join (A B : Finset V) : enc (A ∪ B) = enc A ||| enc B := by
    have hi : f (A ∪ B) = f A ∪ f B := by
      ext x
      obtain ⟨a,rfl⟩ := p.surjective x
      simp only [memf,mem_union]
    change bits (f (A ∪ B)) = bits (f A) ||| bits (f B)
    rw [hi,bits_join]
  have inj (A B : Finset V) (hA : A ⊆ U) (hB : B ⊆ U) (hh : enc A = enc B) : A = B := by
    have e := bits_injective hh
    ext t
    constructor
    · intro ht
      exact (memf ⟨t,hA ht⟩ B).mp (e ▸ (memf ⟨t,hA ht⟩ A).mpr ht)
    · intro ht
      exact (memf ⟨t,hB ht⟩ A).mp (e.symm ▸ (memf ⟨t,hB ht⟩ B).mpr ht)
  have can (A : Finset V) (ha : A ∈ Q) : A ⊆ D ∨ A ⊆ E := by
    obtain ⟨hAF,hA4⟩ := mem_filter.mp ha
    by_contra! h
    have hn (X : Finset V) (hx : X ∈ F) (hX : X.card = 6) : ¬ A ⊆ X := by
      have xS : X ∈ S := mem_filter.mpr ⟨hx,hX⟩
      rw [hS,mem_insert,mem_singleton] at xS
      rcases xS with rfl|rfl
      · exact h.1
      · exact h.2
    have cap := eight_uncovered_quartic_triple_cap F U A hU hsub hu hAF hA4 hn
    change (F.filter (fun A => A.card = 3)).card ≤ max 10 (6+2*S.card) at cap
    omega
  let R := Q.image enc
  have cr : R.card = Q.card := card_image_of_injOn (fun A ha B hb hh =>
    inj A B (hsub _ (mem_filter.mp ha).1) (hsub _ (mem_filter.mp hb).1) hh)
  have go (G H : Finset V) (hGF : G ∈ F) (hHF : H ∈ F)
      (hG : G.card = 6) (hH : H.card = 6)
      (horder : enc G < enc H)
      (hRanks : S = {G,H})
      (hcovered : ∀ X ∈ Q, X ⊆ G ∨ X ⊆ H) : R.card ≤ 15 := by
    have is6 (A : Finset V) (ha : A ∈ F) (hA : A.card = 6) : enc A ∈ sextics :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (bits_lt (f A)),by rw [rank _ (hsub _ ha),hA]; rfl⟩
    have hdec := verified_qcap (enc G) (enc H) (is6 _ hGF hG) (is6 _ hHF hH) horder
    have hboard (a : ℕ) (ha : a ∈ R) : a ∈ qboard (enc G) (enc H) := by
      obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
      obtain ⟨hAF,hA4⟩ := mem_filter.mp hA
      unfold qboard quarts
      apply List.mem_filter.mpr
      refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (bits_lt (f A)),by rw [rank _ (hsub _ hAF),hA4]; rfl⟩,?_⟩
      simp only [Bool.or_eq_true,beq_iff_eq]
      rcases hcovered A hA with h|h
      · exact Or.inl (by rw [← join,union_eq_right.mpr h])
      · exact Or.inr (by rw [← join,union_eq_right.mpr h])
    have hgood (a : ℕ) (ha : a ∈ R) (b : ℕ) (hb : b ∈ R) (_ : a ≠ b) :
        qedge (enc G) (enc H) a b = true := by
      obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
      have hF := hu A (mem_filter.mp hA).1 B (mem_filter.mp hB).1
      unfold qedge
      simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne,← join,rank _ (hsub _ hF)]
      by_cases h6 : (A ∪ B).card = 6
      · have hW : A ∪ B ∈ S := mem_filter.mpr ⟨hF,h6⟩
        rw [hRanks,mem_insert,mem_singleton] at hW
        rcases hW with hw|hw
        · exact Or.inl (Or.inr (congrArg enc hw))
        · exact Or.inr (congrArg enc hw)
      · exact Or.inl (Or.inl (by simpa using h6))
    by_contra! h
    have htrue := searchPairedClique_complete (qedge (enc G) (enc H)) 70 16 _ (board_len ..)
      R hboard h hgood
    exact Bool.noConfusion (hdec.symm.trans htrue)
  have hn : enc D ≠ enc E := fun eq => hDE (inj D E (hsub _ hd.1) (hsub _ he.1) eq)
  have hR : R.card ≤ 15 := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact go D E hd.1 he.1 hd.2 he.2 h hS can
    · have heq : S = {E,D} := by rw [hS]; ext X; simp [or_comm]
      exact go E D he.1 hd.1 he.2 hd.2 h heq (fun A ha => (can A ha).symm)
  exact cr ▸ hR

#print axioms eight_exactly_two_sextics_quartic_cap
end UnionClosedBoundary
