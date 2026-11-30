import CardinalityElevenLPFast
import CardinalityFiniteLPStrong
import Mathlib.Tactic.Ring

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 35000
set_option maxHeartbeats 11000000

private def elevenStrongBase {n : ℕ} (p : ℕ × StrongLPRow n) : Option (ℕ × ShapeLPRow n) :=
  match p.2 with
  | .base r => some (p.1,r)
  | _ => none

private def elevenCliqueTerms {n : ℕ} (p : ℕ × StrongLPRow n) : List (ℕ×ℤ) :=
  match p.2 with
  | .base _ => []
  | .clique u C =>
      (C.map fun a => (a,(p.1:ℤ))) ++ [(u,(p.1:ℤ) * (1-(C.length:ℤ)))]

private def elevenCliques {n : ℕ} (L : StrongLPCombo n) : List (ℕ×ℤ) :=
  L.flatMap elevenCliqueTerms

def fastStrongNodup {n : ℕ} : StrongLPRow n → Prop
  | .base _ => True
  | .clique _ C => C.Nodup

instance {n : ℕ} (r : StrongLPRow n) : Decidable (fastStrongNodup r) := by
  cases r <;> unfold fastStrongNodup <;> infer_instance

private theorem clique_term_eval (a u : ℕ) (w : ℕ) (C : List ℕ) (nd : C.Nodup) :
    (((C.map fun b => (b,(w:ℤ))) ++ [(u,(w:ℤ)*(1-(C.length:ℤ)))]).map (lpTerm a)).sum =
      (w:ℤ)*commonCliqueCoeff C.toFinset u a := by
  rw [List.map_append,List.sum_append,List.map_map]
  have count : C.toFinset.card=C.length := List.toFinset_card_of_nodup nd
  have listed : (List.map ((lpTerm a) ∘ (fun b : ℕ => (b,(w:ℤ)))) C).sum =
      if a∈C.toFinset then (w:ℤ) else 0 := by
    rw [← List.sum_toFinset ((lpTerm a) ∘ (fun b : ℕ => (b,(w:ℤ)))) nd]
    change (∑ b∈C.toFinset, if b=a then (w:ℤ) else 0) = _
    rw [sum_ite_eq']
  rw [listed]
  unfold commonCliqueCoeff
  rw [count]
  by_cases x : a∈C.toFinset <;> by_cases y : u=a
  all_goals simp [lpTerm,indicator,x,y]
  all_goals ring

private theorem strong_sparse_decomp {n : ℕ} (L : StrongLPCombo n)
    (distinct : ∀ p∈L, fastStrongNodup p.2) (a : ℕ) :
    strongComboCoeff L a = lpComboCoeff (L.filterMap elevenStrongBase) a +
        ((elevenCliques L).map (lpTerm a)).sum := by
  induction L with
  | nil => simp [strongComboCoeff,lpComboCoeff,elevenCliques]
  | cons p L ih =>
    have sub : ∀ q∈L,fastStrongNodup q.2 := fun q m => distinct q (List.mem_cons_of_mem p m)
    have top := distinct p (List.mem_cons_self)
    rcases p with ⟨w,r⟩
    change (w:ℤ)*strongCoeff r a + strongComboCoeff L a = _
    rw [ih sub]
    have unfoldC : elevenCliques ((w,r)::L)=elevenCliqueTerms (w,r) ++ elevenCliques L := rfl
    rw [unfoldC,List.map_append,List.sum_append,List.filterMap_cons]
    cases r with
    | base r =>
      simp only [strongCoeff,elevenStrongBase,elevenCliqueTerms,List.map_nil,List.sum_nil,zero_add,
        lpComboCoeff,List.map_cons,List.sum_cons]
      ring
    | clique u C =>
      simp only [strongCoeff,elevenStrongBase,elevenCliqueTerms]
      rw [clique_term_eval a u w C (show C.Nodup from top)]
      ring

/-- Fast arithmetic replay of ordinary and common-union clique constraints
on an eleven-point omission shape. Only the bound proof sees the bit table. -/
def elevenStrongLower (m : ℕ) (L : StrongLPCombo 11) : ℤ :=
  let base := L.filterMap elevenStrongBase
  let t := LPBin.build 11 (sparseCombo base ++ elevenCliques L)
  let T := base.filterMap lpScoreRow
  let total := lpWeightSum T
  ∑ a ∈ range 2048, if m.testBit a then
    let r := rank10Quick a
    min 0 (t.get 11 a + (2*(r:ℤ)+1)*lpMemberWeight T a - ((r:ℤ)+1)*total)
  else 0

theorem elevenStrongLower_eq (s : OmissionShape) (m : ℕ) (L : StrongLPCombo 11)
    (mask : binaryLPSlots 11 s m) (distinct : ∀ p∈L,fastStrongNodup p.2) :
    elevenStrongLower m L=strongNetLower s L := by
  unfold elevenStrongLower strongNetLower
  rw [sum_filter]
  change (∑ a∈range 2048, _) = ∑ a∈range 2048, _
  apply sum_congr rfl
  intro a ha
  have lt := mem_range.mp ha
  rw [show m.testBit a=shapeLPSlot 11 s a from mask ⟨a,lt⟩]
  congr 1
  rw [LPBin.get_build _ _ _ lt,rank11Quick_eq _ lt,strong_sparse_decomp L distinct a,
    lpCombo_sparse_dense,List.map_append,List.sum_append]
  ring

theorem strongPass_from_elevenStrong (s : OmissionShape) (H : List ℕ) (S : List (ℕ×Bool))
    (L : StrongLPCombo 11) (m : ℕ) (mask : binaryLPSlots 11 s m)
    (legal : ∀ p∈L,strongLegal H S p.2)
    (distinct : ∀ p∈L,fastStrongNodup p.2)
    (gap : strongComboRhs L < elevenStrongLower m L) : strongPass s H S L :=
  ⟨legal,elevenStrongLower_eq s m L mask distinct ▸ gap⟩

#print axioms strongPass_from_elevenStrong
end UnionClosedBoundary.FiniteMask
