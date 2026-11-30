import CardinalityEightMarkSexticPair
import CardinalityEightTwoSexticCoreShapes
import CardinalityEightTripleSexticCoverage

namespace UnionClosedBoundary
open Finset EightOneSeven TwoSexticQuartics
variable {V : Type*} [DecidableEq V]

private theorem inverse :
    ∀ a : Fin 256, bits (bitset a.val) = a.val := by decide +kernel

private theorem bits_join (A B : Finset (Fin 8)) : bits (A ∪ B) = bits A ||| bits B := by
  have h := inverse ⟨_,Nat.or_lt_two_pow (n := 8) (bits_lt A) (bits_lt B)⟩
  simpa only [bitset_union,bitset_bits] using h

/-- A family with exactly two sextics and fifteen or more triples has one
six-set containing every triple and every quartic. -/
theorem eight_two_sextic_core (F : Finset (Finset V)) (U : Finset V)
    (hU : U.card = 8) (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hs : (F.filter (fun A => A.card = 6)).card = 2)
    (ht : 15 ≤ (F.filter (fun A => A.card = 3)).card) :
    ∃ D ∈ F, D.card = 6 ∧ (∀ A ∈ F, A.card = 3 → A ⊆ D) ∧
      (∀ A ∈ F, A.card = 4 → A ⊆ D) := by
  classical
  let S := F.filter (fun A => A.card = 6)
  let T := F.filter (fun A => A.card = 3)
  change S.card = 2 at hs
  change 15 ≤ T.card at ht
  obtain ⟨D,E,hDE,hS⟩ := card_eq_two.mp hs
  have hd := mem_filter.mp (show D ∈ S from hS.symm ▸ mem_insert_self ..)
  have he := mem_filter.mp (show E ∈ S from hS.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  have only (A : Finset V) (ha : A ∈ F) (hA : A.card = 6) : A = D ∨ A = E := by
    have hm : A ∈ S := mem_filter.mpr ⟨ha,hA⟩
    simpa only [hS,mem_insert,mem_singleton] using hm
  have tc (A : Finset V) (ha : A ∈ F) (ha3 : A.card = 3) : A ⊆ D ∨ A ⊆ E := by
    obtain ⟨X,hX,h6,hc⟩ := eight_all_triples_covered_at_fourteen F U hU hsub hu
      (show 14 ≤ T.card by omega) A ha ha3
    rcases only X hX h6 with rfl|rfl
    · exact Or.inl hc
    · exact Or.inr hc
  have qc (A : Finset V) (ha : A ∈ F) (ha4 : A.card = 4) : A ⊆ D ∨ A ⊆ E := by
    by_contra! h
    have cap := eight_uncovered_quartic_triple_cap F U A hU hsub hu ha ha4
      (fun X hX h6 => by rcases only X hX h6 with rfl|rfl; exact h.1; exact h.2)
    change T.card ≤ max 10 (6+2*S.card) at cap
    omega
  let p : U ≃ Fin 8 := U.equivFinOfCardEq hU
  let f₀ (A : Finset V) : Finset (Fin 8) := (A.subtype (fun a => a ∈ U)).map p.toEmbedding
  have f0m (a : U) (A : Finset V) : p a ∈ f₀ A ↔ a.val ∈ A := by simp [f₀]
  have f0c (A : Finset V) (ha : A ⊆ U) : (f₀ A).card = A.card := by
    rw [card_map,card_subtype,filter_eq_self.mpr ha]
  have f0ne : f₀ D ≠ f₀ E := by
    intro h
    apply hDE
    ext a
    constructor
    · intro ha
      exact (f0m ⟨a,hsub _ hd.1 ha⟩ E).mp (h ▸ (f0m ⟨a,hsub _ hd.1 ha⟩ D).mpr ha)
    · intro ha
      exact (f0m ⟨a,hsub _ he.1 ha⟩ D).mp (h.symm ▸ (f0m ⟨a,hsub _ he.1 ha⟩ E).mpr ha)
  obtain ⟨σ,h63,hecode⟩ := mark_two_sextics (f₀ D) (f₀ E)
    ((f0c _ (hsub _ hd.1)).trans hd.2) ((f0c _ (hsub _ he.1)).trans he.2) f0ne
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
  let d := enc D
  let e := enc E
  have eqD : d = 63 := h63
  have eqE : e = 95 ∨ e = 207 := hecode
  have con (A B : Finset V) (ha : A ⊆ U) (hb : B ⊆ U) :
      contained (enc A) (enc B) = true ↔ A ⊆ B := by
    simp only [contained,beq_iff_eq,← join]
    exact ⟨fun h => (union_eq_right.mp (inj _ _ (union_subset ha hb) hb h)),
      fun h => congrArg enc (union_eq_right.mpr h)⟩
  have allow (A : Finset V) (ha : A ∈ F) : allowed6 d e (enc A) = true := by
    unfold allowed6
    rw [rank _ (hsub _ ha)]
    simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
    by_cases h6 : A.card = 6
    · rcases only A ha h6 with rfl|rfl
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl
    · exact Or.inl (Or.inl h6)
  have swp (a : ℕ) : allowed6 d e a = allowed6 e d a := by
    apply Bool.eq_iff_iff.mpr
    simp only [allowed6,Bool.or_eq_true]
    tauto
  let TM := T.image enc
  have hTM : TM.card = T.card := card_image_of_injOn (fun X hX Y hY hx =>
    inj _ _ (hsub _ (mem_filter.mp hX).1) (hsub _ (mem_filter.mp hY).1) hx)
  have htmask (A : Finset V) (ha : A ∈ T) : enc A ∈ triples := by
    obtain ⟨hf,h3⟩ := mem_filter.mp ha
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (bits_lt (f A)),by rw [rank _ (hsub _ hf),h3]; rfl⟩
  have oneSide : (∀ A ∈ F, A.card = 3 → A ⊆ D) ∨ (∀ A ∈ F, A.card = 3 → A ⊆ E) := by
    by_contra! h
    obtain ⟨⟨B,hB,hb3,hBD⟩,⟨A,hA,ha3,hAE⟩⟩ := h
    have haD := (tc A hA ha3).resolve_right hAE
    have hbE := (tc B hB hb3).resolve_left hBD
    have hd' := hsub _ hd.1
    have he' := hsub _ he.1
    have ha' := hsub _ hA
    have hb' := hsub _ hB
    let r := enc A
    let s := enc B
    have rT : r ∈ TM := mem_image.mpr ⟨A,mem_filter.mpr ⟨hA,ha3⟩,rfl⟩
    have sT : s ∈ TM := mem_image.mpr ⟨B,mem_filter.mpr ⟨hB,hb3⟩,rfl⟩
    have hsr : s ≠ r := fun h => hBD ((inj _ _ hb' ha' h).symm ▸ haD)
    have rm : r ∈ exclusive d e := by
      refine List.mem_filter.mpr ⟨htmask A (mem_filter.mpr ⟨hA,ha3⟩),?_⟩
      simp only [Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨(con A D ha' hd').mpr haD,Bool.eq_false_iff.mpr (fun x => hAE ((con A E ha' he').mp x))⟩
    have sm : s ∈ exclusive e d := by
      refine List.mem_filter.mpr ⟨htmask B (mem_filter.mpr ⟨hB,hb3⟩),?_⟩
      simp only [Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨(con B E hb' he').mpr hbE,Bool.eq_false_iff.mpr (fun x => hBD ((con B D hb' hd').mp x))⟩
    have ab : allowed6 d e (r ||| s) = true := by rw [← join]; exact allow _ (hu _ hA _ hB)
    have ex : mixedCap d e r s := by
      rcases eqE with e1|e2
      · rw [eqD,e1] at rm sm ab ⊢
        exact mixed_95 r rm s sm ab
      · rw [eqD,e2] at rm sm ab ⊢
        exact mixed_207 r rm s sm ab
    have edge (X Y : Finset V) (hx : X ∈ F) (hy : Y ∈ F) :
        twoRootGood d e r s (enc X) (enc Y) = true := by
      have h := hu _ hx _ hy
      dsimp only [twoRootGood,r,s]
      rw [← join,← join,← join,← join]
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨allow _ h,allow _ (hu _ h _ hA)⟩,allow _ (hu _ h _ hB)⟩,
        allow _ (hu _ (hu _ h _ hA) _ hB)⟩
    let L := (TM.erase r).erase s
    have hc : 13 ≤ L.card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hsr,sT⟩),card_erase_of_mem rT,hTM]
      omega
    have memL (a : ℕ) (ha : a ∈ L) : a ∈ mixedBoard d e r s := by
      obtain ⟨hs,ha⟩ := mem_erase.mp ha
      obtain ⟨hr,ha⟩ := mem_erase.mp ha
      obtain ⟨X,hX,rfl⟩ := mem_image.mp ha
      obtain ⟨hXF,hX3⟩ := mem_filter.mp hX
      refine List.mem_filter.mpr ⟨htmask _ hX,?_⟩
      have hsides : (contained (enc X) d || contained (enc X) e) = true := by
        simp only [Bool.or_eq_true]
        rcases tc X hXF hX3 with h|h
        · exact Or.inl ((con X D (hsub _ hXF) hd').mpr h)
        · exact Or.inr ((con X E (hsub _ hXF) he').mpr h)
      simp [hsides,hr,hs,edge X X hXF hXF]
    have htrue := searchPairedClique_complete (twoRootGood d e r s) 64 13 _ (mixedBoard_len ..)
      L memL hc (fun x hx y hy _ => by
        obtain ⟨X,hX,rfl⟩ := mem_image.mp (mem_erase.mp (mem_erase.mp hx).2).2
        obtain ⟨Y,hY,rfl⟩ := mem_image.mp (mem_erase.mp (mem_erase.mp hy).2).2
        exact edge X Y (mem_filter.mp hX).1 (mem_filter.mp hY).1)
    exact Bool.noConfusion (ex.symm.trans htrue)
  have side (G H : Finset V) (hG : G ∈ F) (hH : H ∈ F)
      (hcover : ∀ A ∈ F, A.card = 4 → A ⊆ G ∨ A ⊆ H)
      (hall : ∀ A ∈ F, A.card = 3 → A ⊆ G)
      (ha6 : ∀ A ∈ F, allowed6 (enc G) (enc H) (enc A) = true)
      (hcap : ∀ q ∈ outerQuartics (enc G) (enc H),
        (innerTriplesForOuterQuartic (enc G) (enc H) q).length ≤ 14) :
      ∀ A ∈ F, A.card = 4 → A ⊆ G := by
    intro A ha h4
    by_contra hn
    have hAH := (hcover A ha h4).resolve_left hn
    have haO : enc A ∈ outerQuartics (enc G) (enc H) := by
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (bits_lt (f A)),
        by rw [rank _ (hsub _ ha),h4]; rfl⟩,?_⟩
      simp only [Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨(con A H (hsub _ ha) (hsub _ hH)).mpr hAH,
        Bool.eq_false_iff.mpr (fun e => hn ((con A G (hsub _ ha) (hsub _ hG)).mp e))⟩
    have hboard (x : ℕ) (hx : x ∈ TM) : x ∈ innerTriplesForOuterQuartic (enc G) (enc H) (enc A) := by
      obtain ⟨X,hX,rfl⟩ := mem_image.mp hx
      obtain ⟨hXF,hX3⟩ := mem_filter.mp hX
      refine List.mem_filter.mpr ⟨htmask _ hX,?_⟩
      simp only [Bool.and_eq_true]
      exact ⟨(con X G (hsub _ hXF) (hsub _ hG)).mpr (hall _ hXF hX3),
        by rw [← join]; exact ha6 _ (hu _ hXF _ ha)⟩
    have cc := (card_le_card (fun x (hx : x ∈ TM) => List.mem_toFinset.mpr (hboard x hx))).trans
      ((List.toFinset_card_le _).trans (hcap _ haO))
    omega
  rcases oneSide with h|h
  · refine ⟨D,hd.1,hd.2,h,side D E hd.1 he.1 qc h allow ?_⟩
    change ∀ q ∈ outerQuartics d e, (innerTriplesForOuterQuartic d e q).length ≤ 14
    rcases eqE with j|j
    · rw [eqD,j]; exact outer_95.1
    · rw [eqD,j]; exact outer_207.1
  · refine ⟨E,he.1,he.2,h,side E D he.1 hd.1 (fun A ha h4 => (qc A ha h4).symm) h ?_ ?_⟩
    · intro A ha
      change allowed6 e d (enc A) = true
      rw [← swp]
      exact allow A ha
    · change ∀ q ∈ outerQuartics e d, (innerTriplesForOuterQuartic e d q).length ≤ 14
      rcases eqE with j|j
      · rw [eqD,j]; exact outer_95.2
      · rw [eqD,j]; exact outer_207.2

#print axioms eight_two_sextic_core
end UnionClosedBoundary
