import CardinalityElevenLPFast
import CardinalityFiniteOmissionProofTree

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

/-- The ordinary certificate may also use one lower bound on a chosen
score, with a nonnegative integer multiplier on the corresponding row. -/
def lowerScoreCoeff {n : ℕ} (i : Fin n) (w : ℕ) (L : ShapeLPCombo n) (a : ℕ) : ℤ :=
  lpComboCoeff L a - (w : ℤ)*singletonMaskScore i a

def lowerScoreNetLower {n : ℕ} (s : OmissionShape)
    (i : Fin n) (w : ℕ) (L : ShapeLPCombo n) : ℤ :=
  ∑ a ∈ (range (2^n)).filter (fun a => shapeLPSlot n s a), min 0 (lowerScoreCoeff i w L a)

def lowerScorePass {n : ℕ} (s : OmissionShape) (H : List ℕ) (S : List (ℕ×Bool))
    (i : Fin n) (b : ℤ) (L : ShapeLPCombo n) (w : ℕ) : Prop :=
  L.all (fun r => lpRowLegal H S r.2)=true ∧
    lpComboRhs L - (w : ℤ)*b < lowerScoreNetLower s i w L

private theorem evalCombo {n : ℕ} (v : ℕ → ℤ) (L : ShapeLPCombo n) :
    lpEval n v (lpComboCoeff L) = (L.map (fun r => (r.1:ℤ)*lpEval n v (lpRowCoeff r.2))).sum := by
  induction L with
  | nil => simp [lpEval,lpComboCoeff]
  | cons r L ih =>
    change (∑ a ∈ range (2^n), ((r.1:ℤ)*lpRowCoeff r.2 a + lpComboCoeff L a)*v a) =
      (r.1:ℤ)*lpEval n v (lpRowCoeff r.2) + (L.map (fun b => (b.1:ℤ)*lpEval n v (lpRowCoeff b.2))).sum
    rw [← ih]
    simp only [lpEval,add_mul,sum_add_distrib,mul_sum,mul_assoc]

theorem lowerScorePass_sound {n s H S} {i : Fin n} {b : ℤ} {w : ℕ} {L : ShapeLPCombo n}
    (M : ShapeLPModel n s H S) (cert : lowerScorePass s H S i b L w)
    (bound : b ≤ lpEval n M.v (singletonMaskScore i)) : False := by
  have normal : lpEval n M.v (lpComboCoeff L) ≤ lpComboRhs L := by
    rw [evalCombo]
    have legal := List.all_eq_true.mp cert.1
    clear cert
    induction L with
    | nil => simp [lpComboRhs]
    | cons r L ih =>
      have row := shapeLPModel_rowValid M r.2 (legal r List.mem_cons_self)
      have tail := ih (fun q h => legal q (List.mem_cons_of_mem r h))
      have head := Int.mul_le_mul_of_nonneg_left row (show 0≤(r.1:ℤ) from Int.natCast_nonneg _)
      exact add_le_add head tail
  have eval : lpEval n M.v (lowerScoreCoeff i w L) =
      lpEval n M.v (lpComboCoeff L) - (w : ℤ)*lpEval n M.v (singletonMaskScore i) := by
    unfold lowerScoreCoeff lpEval
    simp only [sub_mul, mul_assoc, sum_sub_distrib, mul_sum]
  have upper : lpEval n M.v (lowerScoreCoeff i w L) ≤ lpComboRhs L - (w : ℤ)*b := by
    rw [eval]
    exact sub_le_sub normal (Int.mul_le_mul_of_nonneg_left bound (Int.natCast_nonneg _))
  have low : lowerScoreNetLower s i w L ≤ lpEval n M.v (lowerScoreCoeff i w L) := by
    unfold lowerScoreNetLower lpEval
    rw [sum_filter]
    apply sum_le_sum
    intro a _
    cases h : shapeLPSlot n s a
    · simp [M.zero a h]
    · simp only [reduceIte]
      rcases M.binary a with v|v
      · rw [v,mul_zero]
        exact min_le_left .. 
      · rw [v,mul_one]
        exact min_le_right ..
  exact (not_lt_of_ge (low.trans upper)) cert.2

def binaryElevenLowerScore (mask : ℕ) (L : ShapeLPCombo 11) (i : Fin 11) (w : ℕ) : ℤ :=
  let t := LPBin.build 11 (sparseCombo L)
  let T := L.filterMap lpScoreRow
  let tot := lpWeightSum T
  ∑ a ∈ range 2048, if mask.testBit a then
    let r := rank10Quick a
    min 0 (t.get 11 a + (2*(r:ℤ)+1)*lpMemberWeight T a -
      ((r:ℤ)+1)*tot - (w:ℤ)*(if a.testBit i.val then (r:ℤ) else -((r:ℤ)+1)))
  else 0

theorem binaryElevenLowerScore_eq {mask : ℕ} (s : OmissionShape) (L : ShapeLPCombo 11)
    (i : Fin 11) (w : ℕ) (m : binaryLPSlots 11 s mask) :
    binaryElevenLowerScore mask L i w = lowerScoreNetLower s i w L := by
  unfold binaryElevenLowerScore lowerScoreNetLower
  rw [sum_filter]
  apply sum_congr rfl
  intro a ha
  have h := mem_range.mp ha
  rw [m ⟨a,h⟩]
  congr 1
  rw [lowerScoreCoeff,LPBin.get_build _ _ _ h,lpCombo_sparse_dense L,rank11Quick_eq a h]
  rfl

theorem lowerScorePass_from_fast (s : OmissionShape) (H : List ℕ) (S : List (ℕ×Bool))
    (L : ShapeLPCombo 11) (m : ℕ) (mask : binaryLPSlots 11 s m)
    (i : Fin 11) (b : ℤ) (w : ℕ)
    (legal : L.all (fun p => lpRowLegal H S p.2)=true)
    (gap : lpComboRhs L - (w : ℤ)*b < binaryElevenLowerScore m L i w) :
    lowerScorePass s H S i b L w :=
  ⟨legal,(binaryElevenLowerScore_eq s L i w mask) ▸ gap⟩

#print axioms lowerScorePass_sound
#print axioms lowerScorePass_from_fast
end UnionClosedBoundary.FiniteMask
