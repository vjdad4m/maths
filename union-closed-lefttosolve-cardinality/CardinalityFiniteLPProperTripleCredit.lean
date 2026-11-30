import CardinalityFiniteLPTripleCredit
import CardinalityTripleCoatomCredit

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxHeartbeats 2000000

def coatomMask {n : ℕ} (i : Fin n) : ℕ := (2^n-1) ^^^ (2^i.val)

def tripleComplementMask {n : ℕ} (i j k : Fin n) : ℕ :=
  (2^n-1) ^^^ tripleAnchorMask i j k

private theorem decode_complement (n a : ℕ) :
    decode n ((2^n-1) ^^^ a) = univ \ decode n a := by
  ext x
  simp [decode,Nat.testBit_xor]

theorem decode_coatomMask {n : ℕ} (i : Fin n) :
    decode n (coatomMask i) = (univ:Finset (Fin n)).erase i := by
  rw [coatomMask,decode_complement]
  ext x
  simp [decode,Nat.testBit_two_pow,Fin.ext_iff,eq_comm]

theorem coatomMask_lt {n : ℕ} (i : Fin n) : coatomMask i<2^n :=
  Nat.xor_lt_two_pow (by have h := Nat.two_pow_pos n; omega)
    (Nat.pow_lt_pow_right (by decide) i.isLt)

private theorem tripleComplementMask_lt {n : ℕ} (i j k : Fin n) :
    tripleComplementMask i j k < 2^n :=
  Nat.xor_lt_two_pow (by have h := Nat.two_pow_pos n; omega) (tripleAnchorMask_lt i j k)

private theorem decode_tripleComplementMask {n : ℕ} (i j k : Fin n) :
    decode n (tripleComplementMask i j k) = (univ:Finset (Fin n))\{i,j,k} := by
  rw [tripleComplementMask,decode_complement,tripleAnchorMask_decode]

def tripleProper {n : ℕ} (i j k : Fin n) (a : ℕ) : Bool :=
  tripleDisjoint i j k a && !(a==tripleComplementMask i j k)

def tripleProperWeight {n : ℕ} (i j k : Fin n) (a : ℕ) : ℤ :=
  if tripleProper i j k a then ((rank n a - 1 : ℕ):ℤ) else 0

/-- When two coatoms touch a fixed triple in distinct pair traces, its
full complementary mask carries no negative score credit. -/
theorem model_triple_proper_disjoint_credit {n s H S} (M : ShapeLPModel n s H S)
    (i j k : Fin n) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (cy : M.v (coatomMask j)=1) (cz : M.v (coatomMask k)=1)
    (yes : M.v (tripleAnchorMask i j k)=1) :
    0≤lpEval n M.v (singletonMaskScore i)+lpEval n M.v (singletonMaskScore j)+
      lpEval n M.v (singletonMaskScore k)+lpEval n M.v (tripleProperWeight i j k) := by
  classical
  let T := tripleAnchorMask i j k
  let E := (modelMasks M).filter (fun a => tripleProper i j k a)
  have value : (∑ a∈E, ((rank n a-1:ℕ):ℤ))=lpEval n M.v (tripleProperWeight i j k) := by
    unfold E modelMasks lpEval tripleProperWeight
    rw [sum_filter,sum_filter]
    apply sum_congr rfl
    intro a _
    rcases M.binary a with b|b <;> cases tripleProper i j k a <;> simp [b]
  have top : ({i,j,k}:Finset (Fin n))∈modelFamily M := by
    rw [←tripleAnchorMask_decode]
    exact (modelFamily_mem_decode M T (tripleAnchorMask_lt i j k)).mpr yes
  have same (a : ℕ) (al : a<2^n) :
      a=tripleComplementMask i j k ↔ decode n a=(univ:Finset (Fin n))\{i,j,k} := by
    constructor
    · intro aM
      rw [aM,decode_tripleComplementMask]
    · intro aM
      simpa only [code_decode n a al,code_decode n (tripleComplementMask i j k)
        (tripleComplementMask_lt i j k)] using congrArg code
          (aM.trans (decode_tripleComplementMask i j k).symm)
  have cond (a : ℕ) (al : a<2^n) :
      tripleProper i j k a=true ↔ Disjoint (decode n a) ({i,j,k}:Finset (Fin n)) ∧
      decode n a≠(univ:Finset (Fin n))\{i,j,k} := by
    simp [tripleProper,tripleDisjoint_spec,(same a al)]
  have img : ((modelFamily M).filter (fun A => Disjoint A ({i,j,k}:Finset (Fin n)) ∧
      A≠(univ:Finset (Fin n))\{i,j,k})) =
      E.image (decode n) := by
    ext A
    constructor
    · intro a
      obtain ⟨f,c⟩ := mem_filter.mp a
      obtain ⟨b,bM,rfl⟩ := mem_image.mp f
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨bM,(cond b (mem_range.mp (mem_filter.mp bM).1)).mpr c⟩,rfl⟩
    · intro a
      obtain ⟨b,bE,rfl⟩ := mem_image.mp a
      obtain ⟨bM,g⟩ := mem_filter.mp bE
      exact mem_filter.mpr ⟨mem_image_of_mem _ bM,(cond b (mem_range.mp (mem_filter.mp bM).1)).mp g⟩
  have cyF : (univ:Finset (Fin n)).erase j∈modelFamily M := by
    rw [←decode_coatomMask]
    exact (modelFamily_mem_decode M _ (coatomMask_lt j)).mpr cy
  have czF : (univ:Finset (Fin n)).erase k∈modelFamily M := by
    rw [←decode_coatomMask]
    exact (modelFamily_mem_decode M _ (coatomMask_lt k)).mpr cz
  have credit := score_triple_add_proper_disjoint_credit (modelFamily M) univ i j k
    ij ik jk (mem_univ _) (mem_univ _) (mem_univ _) top (modelFamily_closed M) cyF czF
  have filt :
      (∑ A∈(modelFamily M).filter (fun A => Disjoint A ({i,j,k}:Finset (Fin n))),
        if A=(univ:Finset (Fin n))\({i,j,k}:Finset (Fin n)) then 0 else ((A.card-1:ℕ):ℤ))=
      ∑ A∈(modelFamily M).filter (fun A => Disjoint A ({i,j,k}:Finset (Fin n)) ∧
        A≠(univ:Finset (Fin n))\({i,j,k}:Finset (Fin n))), ((A.card-1:ℕ):ℤ) := by
    rw [←filter_filter]
    conv_rhs => rw [sum_filter]
    apply sum_congr rfl
    intro A _
    by_cases q : A=(univ:Finset (Fin n))\({i,j,k}:Finset (Fin n)) <;> simp [q]
  rw [filt] at credit
  rw [modelFamily_score,modelFamily_score,modelFamily_score,img,
    sum_image (fun a aE b bE e => by
      have al := mem_range.mp (mem_filter.mp (mem_filter.mp aE).1).1
      have bl := mem_range.mp (mem_filter.mp (mem_filter.mp bE).1).1
      simpa only [code_decode n a al,code_decode n b bl] using congrArg code e)] at credit
  change 0≤lpEval n M.v (singletonMaskScore i)+lpEval n M.v (singletonMaskScore j)+
    lpEval n M.v (singletonMaskScore k)+(∑ a∈E, ((rank n a-1:ℕ):ℤ)) at credit
  rw [value] at credit
  exact credit

#print axioms model_triple_proper_disjoint_credit
end UnionClosedBoundary.FiniteMask
