import CardinalityElevenLPFast
import CardinalityFiniteDenseLP
import CardinalityElevenStrongFast
import Mathlib.Tactic.Ring

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 35000
set_option maxHeartbeats 11000000

private def elevenDenseBase {n : ℕ} (p : ℕ × DenseLPRow n) : Option (ℕ × ShapeLPRow n) :=
  match p.2 with
  | .core (.base r) => some (p.1,r)
  | _ => none

private def tripleGuardTerms {n : ℕ} (i j k : Fin n) (w : ℤ) : List (ℕ×ℤ) :=
  ((List.range (2^n)).filter (tripleEscape i j k)).map (fun a => (a,-w)) ++
    [(tripleAnchorMask i j k,w)]

private def tripleCreditTerms {n : ℕ} (i j k : Fin n) (w : ℤ) : List (ℕ×ℤ) :=
  ((List.range (2^n)).filter (tripleDisjoint i j k)).map (fun a => (a,-w*((rank n a-1:ℕ):ℤ))) ++
    [(tripleAnchorMask i j k,3*w)]

private def elevenDenseCutTerms {n : ℕ} (p : ℕ × DenseLPRow n) : List (ℕ×ℤ) :=
  match p.2 with
  | .core (.base _) => []
  | .core (.clique u C) =>
      (C.map fun a => (a,(p.1:ℤ))) ++ [(u,(p.1:ℤ) * (1-(C.length:ℤ)))]
  | .ekr u r C =>
      (C.map fun a => (a,(p.1:ℤ))) ++
      [(u,(p.1:ℤ) * ((((rank n u-1).choose (r-1)):ℤ)-(C.length:ℤ)))]
  | .guard i j k => tripleGuardTerms i j k p.1
  | .credit i j k => tripleCreditTerms i j k p.1
  | .triple i j k => (List.range (2^n)).map (fun a => (a,(p.1:ℤ)*tripleFixedCoeff i j k a))
  | .overlap5 => (List.range (2^n)).map (fun a => (a,(p.1:ℤ)*overlapFiveCoeff a))
  | .overlapBonus => (List.range (2^n)).map (fun a => (a,(p.1:ℤ)*overlapFiveBonusCoeff a))

private def elevenDenseCuts {n : ℕ} (L : DenseLPCombo n) : List (ℕ×ℤ) :=
  L.flatMap elevenDenseCutTerms

def fastDenseNodup {n : ℕ} : DenseLPRow n → Prop
  | .core r => fastStrongNodup r
  | .ekr _ _ C => C.Nodup
  | .guard .. | .credit .. | .triple .. | .overlap5 | .overlapBonus => True

instance {n : ℕ} (r : DenseLPRow n) : Decidable (fastDenseNodup r) := by
  cases r <;> unfold fastDenseNodup <;> infer_instance

private theorem cut_term_eval (a u k : ℕ) (w : ℕ) (C : List ℕ) (nd : C.Nodup) :
    (((C.map fun b => (b,(w:ℤ))) ++ [(u,(w:ℤ)*((k:ℤ)-(C.length:ℤ)))]).map (lpTerm a)).sum =
      (w:ℤ)*commonEKRCoeff C.toFinset u k a := by
  rw [List.map_append,List.sum_append,List.map_map]
  have count : C.toFinset.card=C.length := List.toFinset_card_of_nodup nd
  have listed : (List.map ((lpTerm a) ∘ (fun b : ℕ => (b,(w:ℤ)))) C).sum =
      if a∈C.toFinset then (w:ℤ) else 0 := by
    rw [← List.sum_toFinset ((lpTerm a) ∘ (fun b : ℕ => (b,(w:ℤ)))) nd]
    change (∑ b∈C.toFinset, if b=a then (w:ℤ) else 0) = _
    rw [sum_ite_eq']
  rw [listed]
  unfold commonEKRCoeff
  rw [count]
  by_cases x : a∈C.toFinset <;> by_cases y : u=a
  all_goals simp [lpTerm,indicator,x,y]
  all_goals ring

private theorem guard_term_eval {n : ℕ} (i j k : Fin n) (w : ℤ) (a : ℕ) (bound : a<2^n) :
    ((tripleGuardTerms i j k w).map (lpTerm a)).sum = w*tripleGuardCoeff i j k a := by
  let C := (List.range (2^n)).filter (tripleEscape i j k)
  have nd : C.Nodup := List.nodup_range.filter _
  have listed : (C.map (fun b => lpTerm a (b,-w))).sum = if a∈C then -w else 0 := by
    rw [←List.sum_toFinset _ nd]
    change (∑ b∈C.toFinset, if b=a then -w else 0) = _
    rw [sum_ite_eq']
    simp only [List.mem_toFinset]
  unfold tripleGuardTerms
  rw [List.map_append,List.sum_append,List.map_map]
  change (C.map (fun b => lpTerm a (b,-w))).sum + _ = _
  rw [listed]
  have same : a∈C ↔ tripleEscape i j k a=true := by
    simp [C,bound]
  simp only [same]
  unfold tripleGuardCoeff
  by_cases z : tripleAnchorMask i j k=a <;> cases tripleEscape i j k a
  all_goals simp [lpTerm,indicator,z]

private theorem credit_term_eval {n : ℕ} (i j k : Fin n) (w : ℤ) (a : ℕ) (bound : a<2^n) :
    ((tripleCreditTerms i j k w).map (lpTerm a)).sum = w*tripleCreditCoeff i j k a := by
  let C := (List.range (2^n)).filter (tripleDisjoint i j k)
  have nd : C.Nodup := List.nodup_range.filter _
  have listed : (C.map (fun b => lpTerm a (b,-w*((rank n b-1:ℕ):ℤ)))).sum = if a∈C then -w*((rank n a-1:ℕ):ℤ) else 0 := by
    rw [←List.sum_toFinset _ nd]
    change (∑ b∈C.toFinset, if b=a then -w*((rank n b-1:ℕ):ℤ) else 0) = _
    rw [sum_ite_eq']
    simp only [List.mem_toFinset]
  unfold tripleCreditTerms
  rw [List.map_append,List.sum_append,List.map_map]
  change (C.map (fun b => lpTerm a (b,-w*((rank n b-1:ℕ):ℤ)))).sum + _ = _
  rw [listed]
  have same : a∈C ↔ tripleDisjoint i j k a=true := by
    simp [C,bound]
  simp only [same]
  unfold tripleCreditCoeff tripleDisjointWeight
  by_cases z : tripleAnchorMask i j k=a <;> cases tripleDisjoint i j k a
  all_goals simp [lpTerm,indicator,z] <;> ring_nf

private theorem dense_sparse_decomp {n : ℕ} (L : DenseLPCombo n)
    (distinct : ∀ p∈L, fastDenseNodup p.2) (a : ℕ) (bound : a<2^n) :
    denseComboCoeff L a = lpComboCoeff (L.filterMap elevenDenseBase) a +
        ((elevenDenseCuts L).map (lpTerm a)).sum := by
  induction L with
  | nil => simp [denseComboCoeff,lpComboCoeff,elevenDenseCuts]
  | cons p L ih =>
    have sub : ∀ q∈L,fastDenseNodup q.2 := fun q m => distinct q (List.mem_cons_of_mem p m)
    have top := distinct p (List.mem_cons_self)
    rcases p with ⟨w,r⟩
    change (w:ℤ)*denseCoeff r a + denseComboCoeff L a = _
    rw [ih sub]
    have unfoldC : elevenDenseCuts ((w,r)::L)=elevenDenseCutTerms (w,r) ++ elevenDenseCuts L := rfl
    rw [unfoldC,List.map_append,List.sum_append,List.filterMap_cons]
    cases r with
    | core r =>
      cases r with
      | base r =>
        simp only [denseCoeff,strongCoeff,elevenDenseBase,elevenDenseCutTerms,List.map_nil,List.sum_nil,
          zero_add,lpComboCoeff,List.map_cons,List.sum_cons]
        ring
      | clique u C =>
        simp only [denseCoeff,strongCoeff,elevenDenseBase,elevenDenseCutTerms]
        have cut := cut_term_eval a u 1 w C (show C.Nodup from top)
        rw [Nat.cast_one] at cut
        rw [cut,show commonEKRCoeff C.toFinset u 1 a = commonCliqueCoeff C.toFinset u a from rfl]
        ring
    | ekr u r C =>
      simp only [denseCoeff,elevenDenseBase,elevenDenseCutTerms]
      rw [cut_term_eval a u ((rank n u-1).choose (r-1)) w C (show C.Nodup from top)]
      ring
    | guard i j k =>
      simp only [denseCoeff,elevenDenseBase,elevenDenseCutTerms]
      rw [guard_term_eval i j k (w:ℤ) a bound]
      ring
    | credit i j k =>
      simp only [denseCoeff,elevenDenseBase,elevenDenseCutTerms]
      rw [credit_term_eval i j k (w:ℤ) a bound]
      ring
    | triple i j k =>
      simp only [denseCoeff,elevenDenseBase,elevenDenseCutTerms,List.map_map]
      rw [←List.sum_toFinset _ List.nodup_range]
      change (w:ℤ)*tripleFixedCoeff i j k a + _ =
        _ + ((∑ b∈(List.range (2^n)).toFinset,
          if b=a then (w:ℤ)*tripleFixedCoeff i j k b else 0) + _)
      have aIn : a∈(List.range (2^n)).toFinset := List.mem_toFinset.mpr (List.mem_range.mpr bound)
      rw [sum_ite_eq',if_pos aIn]
      ring
    | overlap5 =>
      simp only [denseCoeff,elevenDenseBase,elevenDenseCutTerms,List.map_map]
      rw [←List.sum_toFinset _ List.nodup_range]
      change (w:ℤ)*overlapFiveCoeff a + _ =
        _ + ((∑ b∈(List.range (2^n)).toFinset,
          if b=a then (w:ℤ)*overlapFiveCoeff b else 0) + _)
      have aIn : a∈(List.range (2^n)).toFinset := List.mem_toFinset.mpr (List.mem_range.mpr bound)
      rw [sum_ite_eq',if_pos aIn]
      ring
    | overlapBonus =>
      simp only [denseCoeff,elevenDenseBase,elevenDenseCutTerms,List.map_map]
      rw [←List.sum_toFinset _ List.nodup_range]
      change (w:ℤ)*overlapFiveBonusCoeff a + _ =
        _ + ((∑ b∈(List.range (2^n)).toFinset,
          if b=a then (w:ℤ)*overlapFiveBonusCoeff b else 0) + _)
      have aIn : a∈(List.range (2^n)).toFinset := List.mem_toFinset.mpr (List.mem_range.mpr bound)
      rw [sum_ite_eq',if_pos aIn]
      ring

/-- Fast arithmetic replay of ordinary rows, common-union clique rows,
and uniform intersection bounds on an eleven-point omission shape.
Only the bound proof sees the bit table. -/
def elevenDenseLower (m : ℕ) (L : DenseLPCombo 11) : ℤ :=
  let base := L.filterMap elevenDenseBase
  let t := LPBin.build 11 (sparseCombo base ++ elevenDenseCuts L)
  let T := base.filterMap lpScoreRow
  let total := lpWeightSum T
  ∑ a ∈ range 2048, if m.testBit a then
    let r := rank10Quick a
    min 0 (t.get 11 a + (2*(r:ℤ)+1)*lpMemberWeight T a - ((r:ℤ)+1)*total)
  else 0

theorem elevenDenseLower_eq (s : OmissionShape) (m : ℕ) (L : DenseLPCombo 11)
    (mask : binaryLPSlots 11 s m) (distinct : ∀ p∈L,fastDenseNodup p.2) :
    elevenDenseLower m L=denseNetLower s L := by
  unfold elevenDenseLower denseNetLower
  rw [sum_filter]
  change (∑ a∈range 2048, _) = ∑ a∈range 2048, _
  apply sum_congr rfl
  intro a ha
  have lt := mem_range.mp ha
  rw [show m.testBit a=shapeLPSlot 11 s a from mask ⟨a,lt⟩]
  congr 1
  rw [LPBin.get_build _ _ _ lt,rank11Quick_eq _ lt,dense_sparse_decomp L distinct a lt,
    lpCombo_sparse_dense,List.map_append,List.sum_append]
  ring

theorem densePass_from_elevenDense (s : OmissionShape) (H : List ℕ) (S : List (ℕ×Bool))
    (L : DenseLPCombo 11) (m : ℕ) (mask : binaryLPSlots 11 s m)
    (legal : ∀ p∈L,denseLegal H S p.2)
    (distinct : ∀ p∈L,fastDenseNodup p.2)
    (gap : denseComboRhs L < elevenDenseLower m L) : densePass s H S L :=
  ⟨legal,elevenDenseLower_eq s m L mask distinct ▸ gap⟩

#print axioms densePass_from_elevenDense
end UnionClosedBoundary.FiniteMask
