import CardinalityEightThreeSexticNormalizeBoard
import CardinalityEightThreeSexticNumericBridge
import CardinalityEightTripleSexticCoverage

namespace UnionClosedBoundary
open Finset EightOneSeven TwoSexticQuartics ThreeSexticNormalize
variable {V : Type*} [DecidableEq V]

private theorem inverse :
    ∀ a : Fin 256, bits (bitset a.val) = a.val := by decide +kernel

private theorem bits_join (A B : Finset (Fin 8)) : bits (A ∪ B) = bits A ||| bits B := by
  have h := inverse ⟨_,Nat.or_lt_two_pow (n := 8) (bits_lt A) (bits_lt B)⟩
  simpa only [bitset_union,bitset_bits] using h

/-- With exactly three sextics and at least fifteen triples, one sextic
contains every triple and every quartic. The five possible complement
patterns of the three sextics are verified separately. -/
theorem eight_three_sextic_core (F : Finset (Finset V)) (U : Finset V)
    (hU : U.card = 8) (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hs : (F.filter (fun A => A.card = 6)).card = 3)
    (ht : 15 ≤ (F.filter (fun A => A.card = 3)).card) :
    ∃ D ∈ F, D.card = 6 ∧ (∀ A ∈ F, A.card = 3 → A ⊆ D) ∧
      (∀ A ∈ F, A.card = 4 → A ⊆ D) := by
  classical
  let S := F.filter (fun A => A.card = 6)
  let T := F.filter (fun A => A.card = 3)
  change S.card = 3 at hs
  change 15 ≤ T.card at ht
  let p : U ≃ Fin 8 := U.equivFinOfCardEq hU
  let f₀ (A : Finset V) : Finset (Fin 8) := (A.subtype (fun a => a ∈ U)).map p.toEmbedding
  have f0m (a : U) (A : Finset V) : p a ∈ f₀ A ↔ a.val ∈ A := by simp [f₀]
  have f0c (A : Finset V) (ha : A ⊆ U) : (f₀ A).card = A.card := by
    rw [card_map,card_subtype,filter_eq_self.mpr ha]
  let raw (A : Finset V) := bits (f₀ A)
  have ri (A B : Finset V) (hA : A ⊆ U) (hB : B ⊆ U) (hh : raw A = raw B) : A = B := by
    have e := bits_injective hh
    ext t
    constructor
    · intro ht
      exact (f0m ⟨t,hA ht⟩ B).mp (e ▸ (f0m ⟨t,hA ht⟩ A).mpr ht)
    · intro ht
      exact (f0m ⟨t,hB ht⟩ A).mp (e.symm ▸ (f0m ⟨t,hB ht⟩ B).mpr ht)
  let L := S.image raw
  have sr (A : Finset V) (ha : A ∈ S) : A ⊆ U := hsub _ (mem_filter.mp ha).1
  have rankL : L.card = 3 :=
    (card_image_of_injOn (fun A ha B hb hh => ri _ _ (sr A ha) (sr B hb) hh)).trans hs
  obtain ⟨a,b,c,hab,hbc,hL⟩ := ascending_three L rankL
  have ar : a ∈ L := hL.symm ▸ mem_insert_self .. 
  have br : b ∈ L := hL.symm ▸ mem_insert_of_mem (mem_insert_self ..)
  have cr : c ∈ L := hL.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨D,hD,hd⟩ := mem_image.mp ar
  obtain ⟨E,hE,he⟩ := mem_image.mp br
  obtain ⟨K,hK,hk⟩ := mem_image.mp cr
  have validraw (A : Finset V) (hA : A ∈ S) : raw A ∈ sextics := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (bits_lt (f₀ A)),?_⟩
    change (width (bits (f₀ A)) == 6) = true
    rw [rank_bits,f0c _ (sr A hA),(mem_filter.mp hA).2]
    rfl
  have chk := normalized a b c (hd ▸ validraw _ hD) (he ▸ validraw _ hE)
    (hk ▸ validraw _ hK) hab hbc
  obtain ⟨σ,hσ⟩ := cert_of_bijection _ _ _ chk
  let f (A : Finset V) := (f₀ A).map σ.toEmbedding
  let enc (A : Finset V) := bits (f A)
  have memf (a : U) (A : Finset V) : σ (p a) ∈ f A ↔ a.val ∈ A := by simp [f,f0m]
  have rank (A : Finset V) (hA : A ⊆ U) : width (enc A) = A.card := by
    rw [rank_bits,card_map,f0c _ hA]
  have join (A B : Finset V) : enc (A ∪ B) = enc A ||| enc B := by
    have hi : f (A ∪ B) = f A ∪ f B := by
      ext x
      obtain ⟨y,rfl⟩ := σ.surjective x
      obtain ⟨a,rfl⟩ := p.surjective y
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
  have con (A B : Finset V) (ha : A ⊆ U) (hb : B ⊆ U) :
      contained (enc A) (enc B) = true ↔ A ⊆ B := by
    simp only [contained,beq_iff_eq,← join]
    exact ⟨fun h => (union_eq_right.mp (inj _ _ (union_subset ha hb) hb h)),
      fun h => congrArg enc (union_eq_right.mpr h)⟩
  let HS := S.image enc
  let M := F.image enc
  let MT := T.image enc
  have hSDEK : S = {D,E,K} := by
    apply Subset.antisymm
    · intro X hX
      have hm : raw X ∈ L := mem_image_of_mem _ hX
      rw [hL,mem_insert,mem_insert,mem_singleton] at hm
      simp only [mem_insert,mem_singleton]
      rcases hm with j|j|j
      · exact Or.inl (ri _ _ (sr X hX) (sr D hD) (j.trans hd.symm))
      · exact Or.inr (Or.inl (ri _ _ (sr X hX) (sr E hE) (j.trans he.symm)))
      · exact Or.inr (Or.inr (ri _ _ (sr X hX) (sr K hK) (j.trans hk.symm)))
    · intro X hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> assumption
  have sh : shape HS := by
    change shape (S.image enc)
    rw [hSDEK,image_insert,image_insert,image_singleton]
    exact hσ (f₀ D) (f₀ E) (f₀ K) hd he hk
  have hHS : HS.card = 3 :=
    (card_image_of_injOn (fun A ha B hb hh => inj _ _ (sr A ha) (sr B hb) hh)).trans hs
  have high (a : ℕ) (ha : a ∈ HS) : a ∈ sextics := by
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (bits_lt (f A)),?_⟩
    rw [rank _ (sr A hA),(mem_filter.mp hA).2]
    rfl
  have hMU (a : ℕ) (ha : a ∈ M) (b : ℕ) (hb : b ∈ M) : a ||| b ∈ M := by
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨_,hu _ hA _ hB,join A B⟩
  have good (a : ℕ) (ha : a ∈ M) : allowed HS a = true := by
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
    simp only [allowed,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq,rank _ (hsub _ hA)]
    by_cases h6 : A.card = 6
    · exact Or.inr (mem_image_of_mem _ (mem_filter.mpr ⟨hA,h6⟩))
    · exact Or.inl h6
  have tmM : MT ⊆ M := by
    intro a ha
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem _ (mem_filter.mp hA).1
  have tmcard : MT.card = T.card := card_image_of_injOn (fun A ha B hb hh =>
    inj _ _ (hsub _ (mem_filter.mp ha).1) (hsub _ (mem_filter.mp hb).1) hh)
  have cvr (A : Finset V) (ha : A ∈ F) (r : ℕ) (haR : A.card = r) (hr : r = 3 ∨ r = 4)
      (hcv : ∃ B ∈ S, A ⊆ B) : enc A ∈ covered HS r := by
    obtain ⟨B,hB,hAB⟩ := hcv
    have bM : enc B ∈ HS := mem_image_of_mem _ hB
    apply List.mem_filter.mpr
    constructor
    · rcases hr with rfl|rfl
      · change enc A ∈ triples
        exact List.mem_filter.mpr ⟨List.mem_range.mpr (bits_lt (f A)),
          by rw [rank _ (hsub _ ha),haR]; rfl⟩
      · change enc A ∈ quarts
        exact List.mem_filter.mpr ⟨List.mem_range.mpr (bits_lt (f A)),
          by rw [rank _ (hsub _ ha),haR]; rfl⟩
    · apply List.any_eq_true.mpr
      exact ⟨enc B,List.mem_filter.mpr ⟨high _ bM,decide_eq_true_eq.mpr bM⟩,
        (con A B (hsub _ ha) (sr B hB)).mpr hAB⟩
  have cT (a : ℕ) (ha : a ∈ MT) : a ∈ covered HS 3 := by
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
    obtain ⟨haf,ha3⟩ := mem_filter.mp hA
    obtain ⟨B,hB,h6,hAB⟩ := eight_all_triples_covered_at_fourteen F U hU hsub hu
      (show 14 ≤ T.card by omega) A haf ha3
    exact cvr A haf 3 ha3 (Or.inl rfl) ⟨B,mem_filter.mpr ⟨hB,h6⟩,hAB⟩
  obtain ⟨d,hd,ht_d⟩ := normalized_numeric_core HS M MT sh high hMU good tmM
    (by rw [tmcard]; exact ht) cT hHS
  obtain ⟨C,hC,encC⟩ := mem_image.mp hd
  have hCF := (mem_filter.mp hC).1
  have hC6 := (mem_filter.mp hC).2
  have tC (X : Finset V) (hx : X ∈ F) (h3 : X.card = 3) : X ⊆ C := by
    apply (con X C (hsub _ hx) (sr _ hC)).mp
    rw [encC]
    exact ht_d _ (mem_image_of_mem _ (mem_filter.mpr ⟨hx,h3⟩))
  refine ⟨C,hCF,hC6,tC,?_⟩
  intro Q hQ h4
  by_contra hn
  have cov : ∃ B ∈ S, Q ⊆ B := by
    by_contra! h
    have cap := eight_uncovered_quartic_triple_cap F U Q hU hsub hu hQ h4
      (fun B hB h6 => h B (mem_filter.mpr ⟨hB,h6⟩))
    change T.card ≤ max 10 (6+2*S.card) at cap
    omega
  let q := enc Q
  have qout : q ∈ outer3 HS d := by
    refine List.mem_filter.mpr ⟨cvr Q hQ 4 h4 (Or.inr rfl) cov,?_⟩
    simp only [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro hh
    rw [← encC] at hh
    exact hn ((con Q C (hsub _ hQ) (sr _ hC)).mp hh)
  have boardT (a : ℕ) (ha : a ∈ MT) : a ∈ inside3 HS d q := by
    obtain ⟨X,hX,rfl⟩ := mem_image.mp ha
    obtain ⟨hXF,hX3⟩ := mem_filter.mp hX
    apply List.mem_filter.mpr
    refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (bits_lt (f X)),
      by rw [rank _ (hsub _ hXF),hX3]; rfl⟩,?_⟩
    simp only [Bool.and_eq_true]
    exact ⟨by rw [← encC]; exact (con X C (hsub _ hXF) (sr _ hC)).mpr (tC X hXF hX3),
      good _ (hMU _ (tmM ha) _ (mem_image_of_mem _ hQ))⟩
  have hp := normalizedOuter HS sh d hd q qout
  have he := searchPairedClique_complete (outerGood3 HS q) 64 15 _ (inside3Len ..)
    MT boardT (by rw [tmcard]; exact ht)
    (fun a ha b hb _ => good _ (hMU _ (hMU _ (tmM ha) _ (tmM hb)) _ (mem_image_of_mem _ hQ)))
  exact Bool.noConfusion (hp.symm.trans he)

#print axioms eight_three_sextic_core
end UnionClosedBoundary
