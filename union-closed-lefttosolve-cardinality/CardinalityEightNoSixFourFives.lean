import CardinalityEightNoSixFourFivesBoard
import CardinalityEightTriplePairRelabel

namespace UnionClosedBoundary
open Finset
open EightOneSeven EightNoSixFourFives
variable {V : Type*} [DecidableEq V]

private theorem inv_bits' : ∀ a : Fin 256, bits (bitset a.val) = a.val := by decide +kernel
private theorem enc_union' (A B : Finset (Fin 8)) : bits (A ∪ B) = bits A ||| bits B := by
  have h := inv_bits' ⟨_,Nat.or_lt_two_pow (n := 8) (bits_lt A) (bits_lt B)⟩
  simpa only [bitset_union,bitset_bits] using h

private theorem bits_markA : bits ({0,1,2} : Finset (Fin 8)) = 7 := by decide +kernel
private theorem bits_markB : bits ({0,3,4} : Finset (Fin 8)) = 25 := by decide +kernel

/-- With no sextic and at most four quintics, an eight-point family has
at most twelve triples. This statement does not restrict its seven-sets. -/
theorem eight_no_six_four_fives_triple_cap
    (F : Finset (Finset V)) (U : Finset V) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (h5 : (F.filter (fun A => A.card = 5)).card ≤ 4)
    (h6 : (F.filter (fun A => A.card = 6)).card ≤ 0) :
    (F.filter (fun A => A.card = 3)).card ≤ 12 := by
  classical
  let T := F.filter (fun A => A.card = 3)
  let S := F.filter (fun A => A.card = 6)
  have data (A : Finset V) (ha : A ∈ T) : A ∈ F ∧ A ⊆ U ∧ A.card = 3 :=
    ⟨(mem_filter.mp ha).1,hsub A (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  change T.card ≤ 12
  by_contra! hbig
  have hint : ∃ A ∈ T, ∃ B ∈ T, (A ∩ B).card = 1 := by
    by_contra! hn
    by_cases hdis : ∃ A ∈ T, ∃ B ∈ T, Disjoint A B
    · obtain ⟨A,hA,B,hB,hAB⟩ := hdis
      let away (X : Finset V) := T.filter (fun R => Disjoint R X)
      have cap (X : Finset V) (hx : X ∈ T) : (away X).card ≤ 2 := by
        have h := card_le_card_of_injOn (fun R : Finset V => R ∪ X)
          (s := away X) (t := S)
          (fun R hr => by
            obtain ⟨hR,hD⟩ := mem_filter.mp hr
            exact mem_filter.mpr ⟨hu _ (data _ hR).1 _ (data _ hx).1,by
              rw [card_union_of_disjoint hD,(data _ hR).2.2,(data _ hx).2.2]⟩)
          (fun A hA B hB he => by
            have e := congrArg (fun R => R \ X) he
            simpa only [union_sdiff_cancel_right (mem_filter.mp hA).2,
              union_sdiff_cancel_right (mem_filter.mp hB).2] using e)
        exact (h.trans h6).trans (by decide)
      have cov : T ⊆ away A ∪ away B := by
        intro R hR
        by_cases hrA : Disjoint R A
        · exact mem_union_left _ (mem_filter.mpr ⟨hR,hrA⟩)
        by_cases hrB : Disjoint R B
        · exact mem_union_right _ (mem_filter.mpr ⟨hR,hrB⟩)
        exfalso
        have rA : 2 ≤ (R ∩ A).card := by
          have hz : (R ∩ A).card ≠ 0 := fun h =>
            hrA (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h))
          have ho := hn R hR A hA
          omega
        have rB : 2 ≤ (R ∩ B).card := by
          have hz : (R ∩ B).card ≠ 0 := fun h =>
            hrB (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h))
          have ho := hn R hR B hB
          omega
        have ht := card_le_card (union_subset (inter_subset_left : R ∩ A ⊆ R)
          (inter_subset_left : R ∩ B ⊆ R))
        have hD : Disjoint (R ∩ A) (R ∩ B) := hAB.mono inter_subset_right inter_subset_right
        rw [card_union_of_disjoint hD,(data R hR).2.2] at ht
        omega
      have qt := (card_le_card cov).trans (card_union_le (away A) (away B))
      have a := cap A hA
      have b := cap B hB
      omega
    · push Not at hdis
      have hTT (A : Finset V) (ha : A ∈ T) (B : Finset V) (hb : B ∈ T) : 2 ≤ (A ∩ B).card := by
        have hz : (A ∩ B).card ≠ 0 := fun h =>
          hdis A ha B hb (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h))
        have ho := hn A ha B hb
        omega
      have hl := eight_two_intersecting_triples_le_six T U hU (fun A hA => (data A hA).2)
        (fun A hA B hB => hTT A hA B hB)
      omega
  obtain ⟨A,hA,B,hB,hAB⟩ := hint
  let e : U ≃ Fin 8 := U.equivFinOfCardEq hU
  let to8 (W : Finset V) := (W.subtype (fun x => x ∈ U)).map e.toEmbedding
  have memb (x : U) (W : Finset V) : e x ∈ to8 W ↔ x.val ∈ W := by simp [to8]
  have toCard {W : Finset V} (hw : W ⊆ U) : (to8 W).card = W.card := by
    rw [card_map,card_subtype,filter_eq_self.mpr hw]
  have eInter : to8 (A ∩ B) = to8 A ∩ to8 B := by
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    simp only [memb,mem_inter]
  have hAB' : (to8 A ∩ to8 B).card = 1 := by
    rw [← eInter,toCard (inter_subset_left.trans (data A hA).2.1),hAB]
  obtain ⟨σ,hσA,hσB⟩ := eight_mark_triple_pair _ _
    ((toCard (data A hA).2.1).trans (data A hA).2.2)
    ((toCard (data B hB).2.1).trans (data B hB).2.2) hAB'
  let tr (W : Finset V) := (to8 W).map σ.toEmbedding
  have trCard {W : Finset V} (hw : W ⊆ U) : (tr W).card = W.card := by
    rw [card_map,toCard hw]
  have trMem (x : U) (W : Finset V) : σ (e x) ∈ tr W ↔ x.val ∈ W := by simp [tr,memb]
  have trInj {X Y : Finset V} (hx : X ⊆ U) (hy : Y ⊆ U) (h : tr X = tr Y) : X = Y := by
    ext x
    constructor
    · intro hX
      exact (trMem ⟨x,hx hX⟩ Y).mp (h ▸ (trMem ⟨x,hx hX⟩ X).mpr hX)
    · intro hY
      exact (trMem ⟨x,hy hY⟩ X).mp (h.symm ▸ (trMem ⟨x,hy hY⟩ Y).mpr hY)
  have trUnion (X Y : Finset V) : tr (X ∪ Y) = tr X ∪ tr Y := by
    ext i
    obtain ⟨j,rfl⟩ := σ.surjective i
    obtain ⟨x,rfl⟩ := e.surjective j
    simp only [trMem,mem_union]
  let encode (X : Finset V) := bits (tr X)
  have encInj {X Y : Finset V} (hx : X ⊆ U) (hy : Y ⊆ U) (h : encode X = encode Y) : X = Y :=
    trInj hx hy (bits_injective h)
  have encRank {X : Finset V} (hx : X ⊆ U) : width (encode X) = X.card := by
    rw [rank_bits,trCard hx]
  have encUnion (X Y : Finset V) : encode (X ∪ Y) = encode X ||| encode Y := by
    dsimp [encode]
    rw [trUnion,enc_union']
  let M := F.image encode
  let tm := T.image encode
  have htm : tm.card = T.card := card_image_of_injOn
    (fun X hx Y hy eq => encInj (data _ hx).2.1 (data _ hy).2.1 eq)
  have hMark : marked ⊆ tm := by
    intro v hv
    simp only [marked,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact mem_image.mpr ⟨A,hA,by change bits ((to8 A).map σ.toEmbedding) = 7; rw [hσA,bits_markA]⟩
    · exact mem_image.mpr ⟨B,hB,by change bits ((to8 B).map σ.toEmbedding) = 25; rw [hσB,bits_markB]⟩
  have h2 : marked.card = 2 := by decide +kernel
  have hremaining : 11 ≤ (tm \ marked).card := by
    rw [card_sdiff_of_subset hMark,htm,h2]
    omega
  obtain ⟨R,hR,hRc⟩ := exists_subset_card_eq hremaining
  have hRmem (v : ℕ) (hv : v ∈ R) : v ∈ candidates := by
    obtain ⟨hvt,hvm⟩ := mem_sdiff.mp (hR hv)
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hvt
    have hr := encRank (data _ hX).2.1
    have hw := (data _ hX).2.2
    unfold candidates
    apply List.mem_filter.mpr
    refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (bits_lt (tr X)),?_⟩,?_⟩
    · rw [hr,hw]; rfl
    · simpa [marked,Bool.and_eq_true] using hvm
  have unionM (a : ℕ) (ha : a ∈ M) (b : ℕ) (hb : b ∈ M) : a ||| b ∈ M := by
    obtain ⟨X,hX,rfl⟩ := mem_image.mp ha
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨_,hu _ hX _ hY,encUnion X Y⟩
  have cap (r : ℕ) : (M.filter (fun a => width a = r)).card ≤
      (F.filter (fun A => A.card = r)).card := by
    have hJ : M.filter (fun a => width a = r) ⊆ (F.filter (fun A => A.card = r)).image encode := by
      intro a ha
      obtain ⟨ha,hr⟩ := mem_filter.mp ha
      obtain ⟨X,hX,he⟩ := mem_image.mp ha
      rw [← he,encRank (hsub X hX)] at hr
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hX,hr⟩,he⟩
    exact (card_le_card hJ).trans card_image_le
  have tmM : tm ⊆ M := by
    intro a ha
    obtain ⟨X,hX,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨X,(data _ hX).1,rfl⟩
  exact marked_triple_bound M R unionM ((cap 5).trans h5) ((cap 6).trans h6)
    (hMark.trans tmM) (fun a ha => ⟨hRmem a ha,tmM (mem_sdiff.mp (hR ha)).1⟩) hRc

#print axioms eight_no_six_four_fives_triple_cap
end UnionClosedBoundary
