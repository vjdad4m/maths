import CardinalityOverlapCoatomCredit
import CardinalityFiniteLPProperTripleCredit

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxHeartbeats 4200000

def overlapFiveEmbed : Fin 5 ↪ Fin 11 where
  toFun i := ⟨i.val,by omega⟩
  inj' := by
    intro i j h
    exact Fin.ext (congrArg (fun t : Fin 11 => t.val) h)

def overlapFiveMask : Finset (Fin 11) := (univ : Finset (Fin 5)).map overlapFiveEmbed

def overlapFiveDisjoint (a : ℕ) : Bool :=
  !a.testBit 0 && !a.testBit 1 && !a.testBit 2 && !a.testBit 3 && !a.testBit 4

def overlapFiveProper (a : ℕ) : Bool := overlapFiveDisjoint a && !(a==2016)

def overlapFiveWeight (a : ℕ) : ℤ := if overlapFiveProper a then 4*(rank 11 a:ℤ) else 0

def overlapFiveCoeff (a : ℕ) : ℤ :=
  -(∑ i : Fin 5,singletonMaskScore (overlapFiveEmbed i) a) - overlapFiveWeight a

private theorem disjoint_spec (a : ℕ) :
    overlapFiveDisjoint a=true ↔ Disjoint (decode 11 a) overlapFiveMask := by
  have code : overlapFiveMask=({0,1,2,3,4}:Finset (Fin 11)) := by decide
  unfold overlapFiveDisjoint
  rw [code,Finset.disjoint_left]
  simp only [Bool.and_eq_true,Bool.not_eq_true',decode,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨⟨⟨a0,a1⟩,a2⟩,a3⟩,a4⟩ _ h (rfl|rfl|rfl|rfl|rfl) <;> simp_all
  · intro no
    refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
    · exact Bool.eq_false_iff.mpr (fun h => @no 0 h (by simp))
    · exact Bool.eq_false_iff.mpr (fun h => @no 1 h (by simp))
    · exact Bool.eq_false_iff.mpr (fun h => @no 2 h (by simp))
    · exact Bool.eq_false_iff.mpr (fun h => @no 3 h (by simp))
    · exact Bool.eq_false_iff.mpr (fun h => @no 4 h (by simp))

private theorem proper_spec (a : ℕ) (al : a<2048) :
    overlapFiveProper a=true ↔ Disjoint (decode 11 a) overlapFiveMask ∧
      decode 11 a≠(univ:Finset (Fin 11))\overlapFiveMask := by
  have comp : (univ:Finset (Fin 11))\overlapFiveMask=decode 11 2016 := by decide
  have cond : decode 11 a=decode 11 2016 ↔ a=2016 := by
    constructor
    · intro e
      simpa only [code_decode 11 a al,code_decode 11 2016 (by decide)] using congrArg code e
    · intro e; rw [e]
  simp [overlapFiveProper,disjoint_spec,comp,cond]

/-- A certified linear inequality for the two normalized triples, masks
7 and 25, with the five relevant coatom masks present. -/
theorem lp_overlap_five_model {s H S} (M : ShapeLPModel 11 s H S)
    (l : M.v 7=1) (r : M.v 25=1)
    (co : ∀ i : Fin 5, M.v (coatomMask (overlapFiveEmbed i))=1) :
    lpEval 11 M.v overlapFiveCoeff≤0 := by
  classical
  have L : overlapLeft.map overlapFiveEmbed∈modelFamily M :=
    (show decode 11 7=overlapLeft.map overlapFiveEmbed by decide) ▸
      (modelFamily_mem_decode M 7 (by decide)).mpr l
  have R : overlapRight.map overlapFiveEmbed∈modelFamily M :=
    (show decode 11 25=overlapRight.map overlapFiveEmbed by decide) ▸
      (modelFamily_mem_decode M 25 (by decide)).mpr r
  have W (i : Fin 5) : (univ:Finset (Fin 11)).erase (overlapFiveEmbed i)∈modelFamily M :=
    decode_coatomMask _ ▸ (modelFamily_mem_decode M (coatomMask (overlapFiveEmbed i))
      (coatomMask_lt _)).mpr (co i)
  have credit := score_overlap_add_proper_disjoint_credit (modelFamily M) univ overlapFiveEmbed
    (subset_univ _) L R (modelFamily_closed M) W
  change 0≤(∑ i : Fin 5,score (modelFamily M) (overlapFiveEmbed i))+
    ∑ A∈(modelFamily M).filter (fun A => Disjoint A overlapFiveMask),
      if A=univ\overlapFiveMask then 0 else 4*(A.card:ℤ) at credit
  let E := (modelMasks M).filter (fun a => overlapFiveProper a=true)
  have img : ((modelFamily M).filter (fun A => Disjoint A overlapFiveMask ∧
      A≠univ\overlapFiveMask)) = E.image (decode 11) := by
    ext A
    constructor
    · intro a
      obtain ⟨f,c⟩ := mem_filter.mp a
      obtain ⟨b,bM,rfl⟩ := mem_image.mp f
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨bM,(proper_spec b (mem_range.mp (mem_filter.mp bM).1)).mpr c⟩,rfl⟩
    · intro a
      obtain ⟨b,bE,rfl⟩ := mem_image.mp a
      obtain ⟨bM,g⟩ := mem_filter.mp bE
      exact mem_filter.mpr ⟨mem_image_of_mem _ bM,(proper_spec b (mem_range.mp (mem_filter.mp bM).1)).mp g⟩
  have repl :
      (∑ A∈(modelFamily M).filter (fun A => Disjoint A overlapFiveMask),
      if A=univ\overlapFiveMask then 0 else 4*(A.card:ℤ))=
      ∑ A∈(modelFamily M).filter (fun A => Disjoint A overlapFiveMask ∧
      A≠univ\overlapFiveMask),4*(A.card:ℤ) := by
    rw [←filter_filter]
    conv_rhs => rw [sum_filter]
    apply sum_congr rfl
    intro A _
    by_cases q : A=univ\overlapFiveMask <;> simp [q]
  rw [repl,img,sum_image (fun a aE b bE e => by
    have al := mem_range.mp (mem_filter.mp (mem_filter.mp aE).1).1
    have bl := mem_range.mp (mem_filter.mp (mem_filter.mp bE).1).1
    simpa only [code_decode 11 a al,code_decode 11 b bl] using congrArg code e)] at credit
  have val : (∑ a∈E,4*(rank 11 a:ℤ))=lpEval 11 M.v overlapFiveWeight := by
    unfold E modelMasks lpEval overlapFiveWeight
    rw [sum_filter,sum_filter]
    apply sum_congr rfl
    intro a _
    rcases M.binary a with h|h <;> cases overlapFiveProper a <;> simp [h]
  have scores : (∑ i : Fin 5,score (modelFamily M) (overlapFiveEmbed i))=
      lpEval 11 M.v (fun a => ∑ i : Fin 5,singletonMaskScore (overlapFiveEmbed i) a) := by
    simp only [modelFamily_score,lpEval,sum_mul]
    exact sum_comm
  change 0≤(∑ i : Fin 5,score (modelFamily M) (overlapFiveEmbed i))+
    (∑ a∈E,4*(rank 11 a:ℤ)) at credit
  rw [scores,val] at credit
  unfold lpEval at credit
  change 0≤(∑ a∈range (2^11),(∑ i : Fin 5,singletonMaskScore (overlapFiveEmbed i) a)*M.v a)+
    (∑ a∈range (2^11),overlapFiveWeight a*M.v a) at credit
  unfold lpEval overlapFiveCoeff
  simp only [sub_mul,neg_mul,sum_sub_distrib,sum_neg_distrib]
  omega

#print axioms lp_overlap_five_model
end UnionClosedBoundary.FiniteMask
