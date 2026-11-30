import CardinalityFiniteLPTripleGuard
import CardinalityTripleDisjointCredit

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxHeartbeats 2000000

def tripleDisjoint {n : ℕ} (i j k : Fin n) (a : ℕ) : Bool :=
  !a.testBit i.val && !a.testBit j.val && !a.testBit k.val

def tripleDisjointWeight {n : ℕ} (i j k : Fin n) (a : ℕ) : ℤ :=
  if tripleDisjoint i j k a then ((rank n a - 1 : ℕ):ℤ) else 0

def tripleCreditCoeff {n : ℕ} (i j k : Fin n) (a : ℕ) : ℤ :=
  3*indicator (tripleAnchorMask i j k) a - tripleDisjointWeight i j k a

theorem tripleDisjoint_spec {n : ℕ} (i j k : Fin n) (a : ℕ) :
    tripleDisjoint i j k a=true ↔ Disjoint (decode n a) ({i,j,k}:Finset (Fin n)) := by
  unfold tripleDisjoint
  rw [Finset.disjoint_left]
  simp only [Bool.and_eq_true,Bool.not_eq_true',decode,mem_filter,
    mem_univ,true_and,mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨ai,aj⟩,ak⟩ _ h (rfl|rfl|rfl)
    · simp_all
    · simp_all
    · simp_all
  · intro no
    refine ⟨⟨?_,?_⟩,?_⟩
    · exact Bool.eq_false_iff.mpr (fun a => no a (by simp))
    · exact Bool.eq_false_iff.mpr (fun a => no a (by simp))
    · exact Bool.eq_false_iff.mpr (fun a => no a (by simp))

/-- With a triple known present, its exact score sum and its disjoint
credit give a signed row instead of just a coefficient-cap constraint. -/
theorem model_triple_disjoint_credit {n s H S} (M : ShapeLPModel n s H S)
    (i j k : Fin n) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (yes : M.v (tripleAnchorMask i j k)=1) :
    0≤lpEval n M.v (singletonMaskScore i)+lpEval n M.v (singletonMaskScore j)+
      lpEval n M.v (singletonMaskScore k)+lpEval n M.v (tripleDisjointWeight i j k) := by
  classical
  let T := tripleAnchorMask i j k
  let E := (modelMasks M).filter (fun a => tripleDisjoint i j k a)
  have value : (∑ a∈E, ((rank n a-1:ℕ):ℤ))=lpEval n M.v (tripleDisjointWeight i j k) := by
    unfold E modelMasks lpEval tripleDisjointWeight
    rw [sum_filter,sum_filter]
    apply sum_congr rfl
    intro a _
    rcases M.binary a with b|b <;> cases tripleDisjoint i j k a <;> simp [b]
  have top : ({i,j,k}:Finset (Fin n))∈modelFamily M := by
    rw [←tripleAnchorMask_decode]
    exact (modelFamily_mem_decode M T (tripleAnchorMask_lt i j k)).mpr yes
  have img : ((modelFamily M).filter (fun A => Disjoint A ({i,j,k}:Finset (Fin n)))) =
      E.image (decode n) := by
    ext A
    constructor
    · intro a
      obtain ⟨f,c⟩ := mem_filter.mp a
      obtain ⟨b,bM,rfl⟩ := mem_image.mp f
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨bM,(tripleDisjoint_spec i j k b).mpr c⟩,rfl⟩
    · intro a
      obtain ⟨b,bE,rfl⟩ := mem_image.mp a
      obtain ⟨bM,g⟩ := mem_filter.mp bE
      exact mem_filter.mpr ⟨mem_image_of_mem _ bM,(tripleDisjoint_spec i j k b).mp g⟩
  have credit := score_triple_add_disjoint_credit _ i j k ij ik jk top (modelFamily_closed M)
  rw [modelFamily_score,modelFamily_score,modelFamily_score,img,
    sum_image (fun a aE b bE e => by
      have al := mem_range.mp (mem_filter.mp (mem_filter.mp aE).1).1
      have bl := mem_range.mp (mem_filter.mp (mem_filter.mp bE).1).1
      simpa only [code_decode n a al,code_decode n b bl] using congrArg code e)] at credit
  change 0≤lpEval n M.v (singletonMaskScore i)+lpEval n M.v (singletonMaskScore j)+
    lpEval n M.v (singletonMaskScore k)+(∑ a∈E, ((rank n a-1:ℕ):ℤ)) at credit
  rw [value] at credit
  exact credit

/-- A triple in a negative-score model must receive disjoint-member
credit of at least three. Ranks are interpreted within the mask width. -/
theorem lpTripleCredit_rowValid {n s H S} (M : ShapeLPModel n s H S)
    (i j k : Fin n) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    lpEval n M.v (tripleCreditCoeff i j k) ≤ 0 := by
  classical
  let T := tripleAnchorMask i j k
  let E := (modelMasks M).filter (fun a => tripleDisjoint i j k a)
  have value : (∑ a∈E, ((rank n a-1:ℕ):ℤ))=lpEval n M.v (tripleDisjointWeight i j k) := by
    unfold E modelMasks lpEval tripleDisjointWeight
    rw [sum_filter,sum_filter]
    apply sum_congr rfl
    intro a _
    rcases M.binary a with b|b <;> cases tripleDisjoint i j k a <;> simp [b]
  have eval : lpEval n M.v (tripleCreditCoeff i j k) =
      3*M.v T - lpEval n M.v (tripleDisjointWeight i j k) := by
    unfold lpEval tripleCreditCoeff
    simp only [sub_mul,sum_sub_distrib,mul_assoc,←mul_sum]
    simp only [indicator,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_range,if_pos (tripleAnchorMask_lt i j k)]
    rfl
  rw [eval,←value]
  rcases M.binary T with t|t
  · rw [t]
    simpa only [mul_zero,zero_sub,neg_nonpos] using (sum_nonneg (s:=E) (fun a _ => Int.natCast_nonneg (rank n a-1)))
  have top : ({i,j,k}:Finset (Fin n))∈modelFamily M := by
    rw [←tripleAnchorMask_decode]
    exact (modelFamily_mem_decode M T (tripleAnchorMask_lt i j k)).mpr t
  have img : ((modelFamily M).filter (fun A => Disjoint A ({i,j,k}:Finset (Fin n)))) =
      E.image (decode n) := by
    ext A
    constructor
    · intro a
      obtain ⟨f,c⟩ := mem_filter.mp a
      obtain ⟨b,bM,rfl⟩ := mem_image.mp f
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨bM,(tripleDisjoint_spec i j k b).mpr c⟩,rfl⟩
    · intro a
      obtain ⟨b,bE,rfl⟩ := mem_image.mp a
      obtain ⟨bM,g⟩ := mem_filter.mp bE
      exact mem_filter.mpr ⟨mem_image_of_mem _ bM,(tripleDisjoint_spec i j k b).mp g⟩
  have credit := score_triple_add_disjoint_credit _ i j k ij ik jk top (modelFamily_closed M)
  rw [modelFamily_score,modelFamily_score,modelFamily_score,img,
    sum_image (fun a aE b bE e => by
      have al := mem_range.mp (mem_filter.mp (mem_filter.mp aE).1).1
      have bl := mem_range.mp (mem_filter.mp (mem_filter.mp bE).1).1
      simpa only [code_decode n a al,code_decode n b bl] using congrArg code e)] at credit
  have bi := M.bad i
  have bj := M.bad j
  have bk := M.bad k
  rw [t]
  change 3*1- (∑ a∈E, ((rank n a-1:ℕ):ℤ))≤0
  change 0≤lpEval n M.v (singletonMaskScore i)+lpEval n M.v (singletonMaskScore j)+
    lpEval n M.v (singletonMaskScore k)+ (∑ a∈E, ((rank n a-1:ℕ):ℤ)) at credit
  omega

#print axioms lpTripleCredit_rowValid
end UnionClosedBoundary.FiniteMask
