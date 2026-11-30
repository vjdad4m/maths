import CardinalityOverlapAffineProof
import CardinalityBlockFiberRank
import CardinalityFiniteOmissionLP

namespace UnionClosedBoundary
open Finset FiniteMask
set_option maxHeartbeats 5000000

abbrev overlapLeft : Finset (Fin 5) := {0,1,2}
abbrev overlapRight : Finset (Fin 5) := {0,3,4}

private def overlapVal (H : Finset (Finset (Fin 5))) (a : ℕ) : ℤ :=
  if decode 5 a∈H then 1 else 0

private theorem overlapRank_eq (a : ℕ) (b : a<32) : overlapRank a=(decode 5 a).card := by
  simpa using (show ∀ k : Fin 32, overlapRank k.val=(decode 5 k.val).card from by decide +kernel) ⟨a,b⟩

private theorem val_binary (H) (a) : overlapVal H a=0 ∨ overlapVal H a=1 := by
  unfold overlapVal
  split <;> simp

private theorem val_closed (H : Finset (Finset (Fin 5)))
    (cl : ∀ A∈H,∀ B∈H,A∪B∈H) (a b : ℕ) :
    overlapVal H a+overlapVal H b-overlapVal H (a|||b)≤1 := by
  unfold overlapVal
  rw [decode_union]
  by_cases e : decode 5 a∈H <;> by_cases f : decode 5 b∈H
  · simp [e,f,cl _ e _ f]
  all_goals (simp [e,f]; split <;> omega)

private theorem val_stable (H : Finset (Finset (Fin 5)))
    (st : ∀ A∈H,A∪overlapLeft∈H ∧ A∪overlapRight∈H) (a : ℕ) :
    overlapVal H a≤overlapVal H (a|||7) ∧ overlapVal H a≤overlapVal H (a|||25) := by
  unfold overlapVal
  rw [decode_union,decode_union,show decode 5 7=overlapLeft by decide,
    show decode 5 25=overlapRight by decide]
  by_cases e : decode 5 a∈H
  · obtain ⟨l,r⟩ := st _ e
    rw [if_pos e,if_pos l,if_pos r]
    exact ⟨le_rfl,le_rfl⟩
  · simp only [e,if_false]
    constructor <;> split <;> omega

private theorem val_top (H : Finset (Finset (Fin 5)))
    (top : (univ : Finset (Fin 5))∈H) : overlapVal H 31=1 := by
  simp [overlapVal,show decode 5 31=(univ:Finset (Fin 5)) by decide,top]

private theorem val_eval (H : Finset (Finset (Fin 5))) (w : ℕ → ℤ) :
    overlapEval (overlapVal H) w = ∑ A∈H,w (code A) := by
  classical
  have r : (List.range 32).toFinset=range 32 := by ext a; simp
  have q : ((range 32).filter (fun a => decode 5 a∈H)) = H.image code := by
    ext a
    constructor
    · intro aH
      obtain ⟨b,c⟩ := mem_filter.mp aH
      exact mem_image.mpr ⟨decode 5 a,c,code_decode 5 a (mem_range.mp b)⟩
    · rintro aH
      obtain ⟨A,h,rfl⟩ := mem_image.mp aH
      exact mem_filter.mpr ⟨mem_range.mpr (code_lt A),by simpa only [decode_code] using h⟩
  unfold overlapEval
  rw [←List.sum_toFinset _ List.nodup_range,r]
  simp only [overlapVal,mul_ite,mul_one,mul_zero,←sum_filter]
  rw [q,sum_image (fun A _ B _ e => by simpa only [decode_code] using congrArg (decode 5) e)]

private theorem overlap_sum (r : ℕ) (H : Finset (Finset (Fin 5))) :
    (∑ Q∈H,blockFiberWeight (fun _ => 1) r Q)=
      (r:ℤ)*overlapEval (overlapVal H) overlapSlope+overlapEval (overlapVal H) overlapOffset := by
  classical
  rw [val_eval,val_eval,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro Q _
  have eq : overlapRank (code Q)=Q.card := by
    simpa only [decode_code] using overlapRank_eq (code Q) (code_lt Q)
  rw [blockFiberWeight_rank,show (∑ i∈Q,(1:ℕ))=Q.card by simp,Nat.cast_add]
  simp only [overlapSlope,overlapOffset,eq]
  ring

/-- Two triples meeting in exactly one point stabilize the same five
coordinates. Their combined score can only have a negative outside
fiber when the disjoint footprint itself is present. -/
theorem overlap_fiber_disjoint_credit
    (r : ℕ) (H : Finset (Finset (Fin 5)))
    (top : (univ : Finset (Fin 5))∈H)
    (cl : ∀ A∈H,∀ B∈H,A∪B∈H)
    (st : ∀ A∈H,A∪overlapLeft∈H ∧ A∪overlapRight∈H) :
    -(if (∅:Finset (Fin 5))∈H then 4*(r:ℤ) else 0)≤
      ∑ Q∈H, blockFiberWeight (fun _ => 1) r Q := by
  classical
  rw [overlap_sum]
  let v := overlapVal H
  have hb := val_binary H
  have hc (a b : ℕ) (_ : a<32) (_ : b<32) := val_closed H cl a b
  have hs (a : ℕ) (_ : a<32) := val_stable H st a
  have ht := val_top H top
  by_cases e : (∅:Finset (Fin 5))∈H
  · rw [if_pos e]
    have slope := overlapSlope_all v hb hc hs ht
    have offset := overlapOffset_all v hb hc hs ht
    change -(4*(r:ℤ))≤(r:ℤ)*overlapEval v overlapSlope+overlapEval v overlapOffset
    calc
      -(4*(r:ℤ)) = (r:ℤ)*(-4) := by ring
      _ ≤ (r:ℤ)*overlapEval v overlapSlope := Int.mul_le_mul_of_nonneg_left slope (Int.natCast_nonneg _)
      _ ≤ _ := by omega
  · rw [if_neg e,neg_zero]
    have no : v 0=0 := by simp [v,overlapVal,show decode 5 0=(∅:Finset (Fin 5)) by decide,e]
    have slope := overlapSlope_no_empty v hb hc hs ht no
    have offset := overlapOffset_no_empty v hb hc hs ht no
    have h := Int.mul_nonneg (Int.natCast_nonneg r) slope
    change 0≤(r:ℤ)*overlapEval v overlapSlope+overlapEval v overlapOffset
    omega

/-- The full outside footprint has zero deficit whenever all five
coatom traces are present. -/
theorem overlap_fiber_coatoms
    (r : ℕ) (H : Finset (Finset (Fin 5)))
    (top : (univ : Finset (Fin 5))∈H)
    (cl : ∀ A∈H,∀ B∈H,A∪B∈H)
    (st : ∀ A∈H,A∪overlapLeft∈H ∧ A∪overlapRight∈H)
    (coatoms : ∀ A : Finset (Fin 5), A.card=4 → A∈H) :
    0≤∑ Q∈H,blockFiberWeight (fun _ => 1) r Q := by
  classical
  rw [overlap_sum]
  let v := overlapVal H
  have hb := val_binary H
  have hc (a b : ℕ) (_ : a<32) (_ : b<32) := val_closed H cl a b
  have hs (a : ℕ) (_ : a<32) := val_stable H st a
  have ht := val_top H top
  have ha (a : ℕ) (b : a<32) (c : overlapRank a=4) : v a=1 := by
    have e : (decode 5 a).card=4 := (overlapRank_eq a b).symm.trans c
    simp [v,overlapVal,coatoms _ e]
  have slope := overlapSlope_coatoms v hb hc hs ht ha
  have offset := overlapOffset_coatoms v hb hc hs ht ha
  have h := Int.mul_nonneg (Int.natCast_nonneg r) slope
  change 0≤(r:ℤ)*overlapEval v overlapSlope+overlapEval v overlapOffset
  omega

/-- An outside fiber not containing its bare footprint delivers at
least its outside size plus five units of positive score on the overlapping triple anchor. -/
theorem overlap_fiber_no_empty_gain
    (r : ℕ) (H : Finset (Finset (Fin 5)))
    (top : (univ : Finset (Fin 5))∈H)
    (cl : ∀ A∈H,∀ B∈H,A∪B∈H)
    (st : ∀ A∈H,A∪overlapLeft∈H ∧ A∪overlapRight∈H)
    (noEmpty : (∅:Finset (Fin 5))∉H) :
    (r:ℤ)+5≤∑ Q∈H,blockFiberWeight (fun _ => 1) r Q := by
  classical
  rw [overlap_sum]
  let v := overlapVal H
  have hb := val_binary H
  have hc (a b : ℕ) (_ : a<32) (_ : b<32) := val_closed H cl a b
  have hs (a : ℕ) (_ : a<32) := val_stable H st a
  have ht := val_top H top
  have no : v 0=0 := by simp [v,overlapVal,show decode 5 0=(∅:Finset (Fin 5)) by decide,noEmpty]
  have slope := overlapSlope_no_empty_strict v hb hc hs ht no
  have offset := overlapOffset_no_empty v hb hc hs ht no
  have h := Int.mul_le_mul_of_nonneg_left slope (Int.natCast_nonneg r)
  rw [Int.mul_one] at h
  change (r:ℤ)+5≤(r:ℤ)*overlapEval v overlapSlope+overlapEval v overlapOffset
  omega

/-- The zero-footprint slice contains the two triples and the full
five-point anchor. Every other nonempty trace has at least three points,
so this single slice contributes at least 22 units. -/
theorem overlap_fiber_zero_gain (H : Finset (Finset (Fin 5)))
    (top : (univ : Finset (Fin 5))∈H) (lt : overlapLeft∈H) (rt : overlapRight∈H)
    (hmin : ∀ A∈H,A.Nonempty → 3≤A.card) :
    22≤∑ Q∈H,blockFiberWeight (fun _ => 1) 0 Q := by
  classical
  let P : Finset (Finset (Fin 5)) := {overlapLeft,overlapRight,univ}
  let W := blockFiberWeight (fun _ : Fin 5 => 1) 0
  have inc : P⊆insert ∅ H := by
    intro A a
    simp only [P,mem_insert,mem_singleton] at a
    rcases a with rfl|rfl|rfl
    · exact mem_insert_of_mem lt
    · exact mem_insert_of_mem rt
    · exact mem_insert_of_mem top
  have sumP : (∑ A∈P,W A)=27 := by decide +kernel
  have emptyW : W ∅ = -5 := by decide +kernel
  have rest : (-5:ℤ)≤∑ Q∈(insert ∅ H)\P,W Q := by
    have low : (∑ Q∈(insert ∅ H)\P, if Q=∅ then (-5:ℤ) else 0)≤
        ∑ Q∈(insert ∅ H)\P,W Q := by
      apply sum_le_sum
      intro Q q
      by_cases e : Q=∅
      · subst Q; rw [if_pos rfl,emptyW]
      have qH := (mem_insert.mp (mem_sdiff.mp q).1).resolve_left e
      have ge := hmin Q qH (nonempty_iff_ne_empty.mpr e)
      have le : Q.card≤5 := by simpa using card_le_univ Q
      have w : W Q = ((2*(Q.card:ℤ))-5)*(Q.card:ℤ)-(5-(Q.card:ℤ)) := by
        change blockFiberWeight (fun _ : Fin 5 => 1) 0 Q = _
        rw [blockFiberWeight_rank]
        rw [show (∑ _∈Q,(1:ℕ))=Q.card by simp]
        simp
      rw [if_neg e,w]
      rcases (show Q.card=3 ∨ Q.card=4 ∨ Q.card=5 by omega) with h|h|h <;> simp [h]
    have neg : (-5:ℤ)≤∑ Q∈(insert ∅ H)\P, if Q=∅ then (-5:ℤ) else 0 := by
      rw [sum_ite_eq']
      split <;> decide
    exact neg.trans low
  have t := sum_sdiff (f:=W) inc
  have total : 22≤∑ Q∈insert ∅ H,W Q := by omega
  by_cases empty : (∅:Finset (Fin 5))∈H
  · rwa [insert_eq_of_mem empty] at total
  · rw [sum_insert empty,emptyW] at total
    change 22≤∑ Q∈H,W Q
    omega

#print axioms overlap_fiber_no_empty_gain
#print axioms overlap_fiber_zero_gain
#print axioms overlap_fiber_disjoint_credit
#print axioms overlap_fiber_coatoms
end UnionClosedBoundary
