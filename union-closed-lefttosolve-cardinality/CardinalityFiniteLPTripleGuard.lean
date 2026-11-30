import CardinalityDominatedTriple
import CardinalityShapeModelDecode

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxHeartbeats 1000000

def tripleAnchorMask {n : ℕ} (i j k : Fin n) : ℕ :=
  (2^i.val) ||| ((2^j.val) ||| (2^k.val))

def tripleEscape {n : ℕ} (i j k : Fin n) (a : ℕ) : Bool :=
  a.testBit k.val && !a.testBit i.val && !a.testBit j.val

def tripleGuardCoeff {n : ℕ} (i j k : Fin n) (a : ℕ) : ℤ :=
  indicator (tripleAnchorMask i j k) a - if tripleEscape i j k a then 1 else 0

theorem tripleAnchorMask_decode {n : ℕ} (i j k : Fin n) :
    decode n (tripleAnchorMask i j k) = {i,j,k} := by
  ext x
  simp only [decode,mem_filter,mem_univ,true_and,tripleAnchorMask,Nat.testBit_or,
    Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,mem_insert,mem_singleton]
  constructor
  · rintro (h|h|h)
    · exact Or.inl (Fin.ext h.symm)
    · exact Or.inr (Or.inl (Fin.ext h.symm))
    · exact Or.inr (Or.inr (Fin.ext h.symm))
  · rintro (rfl|rfl|rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem tripleAnchorMask_lt {n : ℕ} (i j k : Fin n) :
    tripleAnchorMask i j k < 2^n :=
  Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) i.isLt)
    (Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) j.isLt)
      (Nat.pow_lt_pow_right (by decide) k.isLt))

/-- A triple in a negative-score model has an escape for each of its
points: a family member containing that point and neither other point. -/
theorem lpTripleGuard_rowValid {n s H S} (M : ShapeLPModel n s H S)
    (i j k : Fin n) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    lpEval n M.v (tripleGuardCoeff i j k)≤0 := by
  classical
  let T := tripleAnchorMask i j k
  let E := (range (2^n)).filter (fun a => tripleEscape i j k a)
  have eval : lpEval n M.v (tripleGuardCoeff i j k) = M.v T - ∑ a∈E,M.v a := by
    unfold lpEval tripleGuardCoeff
    simp only [sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul]
    rw [←sum_filter]
    simp only [indicator,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_range,if_pos (tripleAnchorMask_lt i j k)]
    rfl
  rw [eval]
  have vnon (a : ℕ) : 0≤M.v a := by rcases M.binary a with h|h <;> omega
  rcases M.binary T with t|t
  · rw [t]
    exact sub_nonpos.mpr (sum_nonneg (fun a _ => vnon a))
  have top : ({i,j,k}:Finset (Fin n))∈modelFamily M := by
    rw [←tripleAnchorMask_decode]
    exact (modelFamily_mem_decode M T (tripleAnchorMask_lt i j k)).mpr t
  have e : ∃ A∈modelFamily M,k∈A ∧ i∉A ∧ j∉A := by
    by_contra! none
    have guard (A : Finset (Fin n)) (a : A∈modelFamily M) (ak : k∈A) : i∈A ∨ j∈A := by
      by_cases ai : i∈A
      · exact Or.inl ai
      · exact Or.inr (none A a ak ai)
    have pos := score_pair_of_dominated_triple _ i j k ij ik jk top (modelFamily_closed M) guard
    rw [modelFamily_score,modelFamily_score] at pos
    have ai := M.bad i
    have aj := M.bad j
    omega
  obtain ⟨A,af,ak,ai,aj⟩ := e
  obtain ⟨a,ap,rfl⟩ := mem_image.mp af
  obtain ⟨ar,ha⟩ := mem_filter.mp ap
  have kb : a.testBit k.val=true := (mem_filter.mp ak).2
  have ib : a.testBit i.val=false := Bool.eq_false_iff.mpr (fun p => ai (mem_filter.mpr ⟨mem_univ _,p⟩))
  have jb : a.testBit j.val=false := Bool.eq_false_iff.mpr (fun p => aj (mem_filter.mpr ⟨mem_univ _,p⟩))
  have ae : a∈E := mem_filter.mpr ⟨ar,by simp [tripleEscape,kb,ib,jb]⟩
  have one : 1≤∑ b∈E,M.v b :=
    ha ▸ single_le_sum (fun b _ => vnon b) ae
  omega

/-- A prerequisite removes any triple containing both its endpoints:
the third point and the prerequisite would otherwise have nonnegative
combined score by the dominated-triple theorem. -/
theorem model_triple_absent_of_prerequisite {n s H S} (M : ShapeLPModel n s H S)
    (i j k : Fin n) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (h : ∀ a < 2^n, M.v a=1 → a.testBit k.val=true → a.testBit i.val=true) :
    M.v (tripleAnchorMask i j k)=0 := by
  rcases M.binary (tripleAnchorMask i j k) with no|yes
  · exact no
  exfalso
  have top : ({i,j,k}:Finset (Fin n))∈modelFamily M := by
    rw [←tripleAnchorMask_decode]
    exact (modelFamily_mem_decode M _ (tripleAnchorMask_lt i j k)).mpr yes
  have guard (A : Finset (Fin n)) (a : A∈modelFamily M) (ak : k∈A) : i∈A ∨ j∈A := by
    obtain ⟨b,bM,rfl⟩ := mem_image.mp a
    obtain ⟨br,bv⟩ := mem_filter.mp bM
    exact Or.inl (mem_filter.mpr ⟨mem_univ _,h b (mem_range.mp br) bv (mem_filter.mp ak).2⟩)
  have pos := score_pair_of_dominated_triple _ i j k ij ik jk top (modelFamily_closed M) guard
  rw [modelFamily_score,modelFamily_score] at pos
  have bi := M.bad i
  have bj := M.bad j
  omega

#print axioms model_triple_absent_of_prerequisite
#print axioms lpTripleGuard_rowValid
end UnionClosedBoundary.FiniteMask
