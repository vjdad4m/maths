import CardinalityEightTriplePairRelabel
import CardinalityEightOneSevenBoard

namespace UnionClosedBoundary
open Finset EightOneSeven
variable {V : Type*} [DecidableEq V]

/-- Normalize two intersecting triples, retaining their common coordinate. -/
theorem encode_marked_triples
    (U A B : Finset V) (hU : U.card = 8) (hAU : A ⊆ U) (hBU : B ⊆ U)
    (hA : A.card = 3) (hB : B.card = 3) (hI : (A ∩ B).card = 1) :
    ∃ enc : Finset V → ℕ, ∃ x : V, x ∈ U ∧ enc A = 7 ∧ enc B = 25 ∧
      (∀ C ⊆ U, enc C < 256 ∧ width (enc C) = C.card) ∧
      (∀ C ⊆ U, ∀ D ⊆ U, enc C = enc D → C = D) ∧
      (∀ C, (enc C).testBit 0 = true ↔ x ∈ C) ∧
      (∀ C ⊆ U, ∀ D ⊆ U, (C ∩ D).Nonempty → enc C &&& enc D ≠ 0) := by
  classical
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
    rw [← eInter,toCard (inter_subset_left.trans hAU),hI]
  obtain ⟨σ,hσA,hσB⟩ := eight_mark_triple_pair _ _
    ((toCard hAU).trans hA)
    ((toCard hBU).trans hB) hAB'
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
  let encode (X : Finset V) := bits (tr X)
  have encInj {X Y : Finset V} (hx : X ⊆ U) (hy : Y ⊆ U) (h : encode X = encode Y) : X = Y :=
    trInj hx hy (bits_injective h)
  have encRank {X : Finset V} (hx : X ⊆ U) : width (encode X) = X.card := by
    rw [rank_bits,trCard hx]
  let e' := e.trans σ
  let k := e'.symm 0
  have hk : σ (e k) = 0 := e'.apply_symm_apply _
  have membits (y : U) (C : Finset V) : (encode C).testBit (σ (e y)).val = true ↔ y.val ∈ C := by
    have hm : σ (e y) ∈ bitset (bits (tr C)) ↔ y.val ∈ C := by
      rw [bitset_bits]
      exact trMem y C
    simpa [bitset,encode] using hm
  have hzero (C : Finset V) : (encode C).testBit 0 = true ↔ k.val ∈ C := by
    have hm := membits k C
    rw [hk] at hm
    exact hm
  refine ⟨encode,k.val,k.property,?_,?_,fun C hC => ⟨bits_lt (tr C),encRank hC⟩,
        fun C hC D hD h => encInj hC hD h,hzero,?_⟩
  · change bits ((to8 A).map σ.toEmbedding) = 7
    rw [hσA]
    decide +kernel
  · change bits ((to8 B).map σ.toEmbedding) = 25
    rw [hσB]
    decide +kernel
  · intro C hC D _ hCD hfalse
    obtain ⟨y,hy⟩ := hCD
    obtain ⟨hyC,hyD⟩ := mem_inter.mp hy
    let z : U := ⟨y,hC hyC⟩
    have ef := congrArg (fun n : ℕ => n.testBit (σ (e z)).val) hfalse
    rw [Nat.testBit_and,(membits z C).mpr hyC,(membits z D).mpr hyD] at ef
    simp at ef

#print axioms encode_marked_triples
end UnionClosedBoundary
