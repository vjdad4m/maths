import CardinalityThreeGateJointArithmetic
import CardinalityThreeGateFiberObstructions

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- The exterior contribution when all members in a fiber have the
same set of exterior points. Its total cardinality can vary by trace. -/
def exteriorRankScore (N r k : ℤ) : ℤ := (2*r-N)*(r+k)-(N-r)

def jointTraceScore (G : Finset V) (N r : ℕ) (P : Finset V) : ℤ :=
  (3*(N:ℤ))*framedGateScore G r P+exteriorRankScore N r P.card

private theorem rank_entry (G P : Finset V) (N r : ℕ) (gcard : G.card=3) (pg : P⊆G) :
    jointTraceScore G N r P=jointGateRank N r P.card := by
  rw [jointTraceScore,framedGateScore,memberBlockScore_formula,gateImbalance,
    inter_eq_left.mpr pg,gcard,jointGateRank,exteriorRankScore]
  ring

private theorem full_entry (G T : Finset V) (N r : ℕ) (gcard : G.card=3) (gT : G⊆T) :
    jointTraceScore G N r T=jointGateTop N r T.card := by
  rw [jointTraceScore,framedGateScore,memberBlockScore_formula,gateImbalance,
    inter_eq_right.mpr gT,gcard,jointGateTop,exteriorRankScore]
  ring

/-- The exterior pays for the two exceptional types of gate deficit
in this arbitrary-order ratio range. No assumption on the distribution
of exterior sizes or on the pattern of small traces is needed. -/
theorem three_gate_joint_trace_budget
    (H : Finset (Finset V)) (T G : Finset V) (N r : ℕ)
    (gT : G⊆T) (gc : G.card=3) (tH : T∈H) (tLarge : 37≤T.card)
    (ratio : N≤5*T.card) (rBound : r≤N)
    (small : ∀ P∈H.erase T,P⊆G)
    (cl : ∀ A∈H,∀ B∈H,A∪B∈H) :
    0≤∑ P∈H,jointTraceScore G N r P := by
  classical
  let E := H.erase T
  let n (k : ℕ) := (E.filter (fun P => P.card=k)).card
  let w (k : ℕ) := jointGateRank N r k
  have rcap (P : Finset V) (p : P∈E) : P.card≤3 := gc ▸ card_le_card (small P p)
  have sumRanks :
      (∑ P∈H,jointTraceScore G N r P)=jointGateTop N r T.card+
        (if ∅∈E then w 0 else 0)+w 1*(n 1:ℤ)+w 2*(n 2:ℤ)+w 3*(n 3:ℤ) := by
    rw [←sum_erase_add H _ tH,full_entry G T N r gc gT]
    have entry (P : Finset V) (p : P∈E) :
        jointTraceScore G N r P =
           ((if P=∅ then w 0 else 0)+(if P.card=1 then w 1 else 0)) +
           ((if P.card=2 then w 2 else 0)+(if P.card=3 then w 3 else 0)) := by
      rw [rank_entry G P N r gc (small P p)]
      have c := rcap P p
      have cases : P.card=0 ∨ P.card=1 ∨ P.card=2 ∨ P.card=3 := by omega
      rcases cases with c|c|c|c
      · have e := card_eq_zero.mp c
        simp [e,w]
      · have e : P≠∅ := (card_pos.mp (by omega)).ne_empty
        simp [c,e,w]
      · have e : P≠∅ := (card_pos.mp (by omega)).ne_empty
        simp [c,e,w]
      · have e : P≠∅ := (card_pos.mp (by omega)).ne_empty
        simp [c,e,w]
    have rankSum (k : ℕ) :
        (∑ P∈E,if P.card=k then w k else 0)=w k*(n k:ℤ) := by
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      ring
    have zer : (∑ P∈E,if P=∅ then w 0 else 0)=(if ∅∈E then w 0 else 0) :=
      sum_ite_eq' _ _ _
    rw [sum_congr rfl entry,sum_add_distrib,sum_add_distrib,sum_add_distrib,zer,rankSum,rankSum,rankSum]
    ring
  have cap : n 1≤3 := by
    have h : E.filter (fun P => P.card=1)⊆G.powersetCard 1 := by
      intro P p
      obtain ⟨pe,one⟩ := mem_filter.mp p
      exact mem_powersetCard.mpr ⟨small P pe,one⟩
    have h' := card_le_card h
    rwa [card_powersetCard,gc,Nat.choose_one_right] at h'
  have forced := three_gate_forced_pairs H T G gT gc small cl
  change (n 1).choose 2≤n 2 at forced
  have trip (s3 : n 1=3) : 1≤n 3 := by
    let S := E.filter (fun P => P.card=1)
    have cover : S⊆G.powersetCard 1 := by
      intro P p
      obtain ⟨pe,one⟩ := mem_filter.mp p
      exact mem_powersetCard.mpr ⟨small P pe,one⟩
    have equal : S=G.powersetCard 1 := eq_of_subset_of_card_le cover (by
      rw [card_powersetCard,gc,Nat.choose_one_right]
      exact s3.ge)
    have gg : G∈H := union_of_available_singletons H cl G (card_pos.mp (by omega)) (by
      intro x xg
      have h : ({x}:Finset V)∈S := equal ▸
        mem_powersetCard.mpr ⟨singleton_subset_iff.mpr xg,card_singleton _⟩
      exact (mem_erase.mp (mem_filter.mp h).1).2)
    have ng : G≠T := by
      intro h
      rw [h] at gc
      omega
    have q : G∈E.filter (fun P => P.card=3) :=
      mem_filter.mpr ⟨mem_erase.mpr ⟨ng,gg⟩,gc⟩
    exact card_pos.mpr ⟨G,q⟩
  have e0 : w 0≤(if ∅∈E then w 0 else 0) := by
    split
    · exact le_refl _
    · exact jointGateRank_empty_nonpositive N r (by omega) (by exact_mod_cast rBound)
  have wp : 0≤w 2 := jointGateRank_pair_nonnegative N r (by omega) (by omega)
  have wq : 0≤w 3 := jointGateRank_triple_nonnegative N r (by omega) (by omega)
  have qPos : 0≤w 3*(n 3:ℤ) := mul_nonneg wq (by omega)
  have pPos : 0≤w 2*(n 2:ℤ) := mul_nonneg wp (by omega)
  have base := jointGateRank_floor N r T.card (by omega) (by omega)
    (by exact_mod_cast tLarge) (by exact_mod_cast ratio)
  change 0≤jointGateTop N r T.card+w 0 ∧
    0≤jointGateTop N r T.card+w 0+w 1 ∧
    0≤jointGateTop N r T.card+w 0+2*w 1+w 2 ∧
    0≤jointGateTop N r T.card+w 0+3*w 1+3*w 2+w 3 at base
  obtain ⟨b0,b1,b2,b3⟩ := base
  rw [sumRanks]
  have cases : n 1=0 ∨ n 1=1 ∨ n 1=2 ∨ n 1=3 := by omega
  rcases cases with h|h|h|h
  · rw [h,Nat.cast_zero,mul_zero]
    omega
  · rw [h,Nat.cast_one,mul_one]
    omega
  · rw [h] at forced ⊢
    have hh : 1≤n 2 := forced
    have pairCap := Int.mul_le_mul_of_nonneg_left (show (1:ℤ)≤(n 2:ℤ) by omega) wp
    push_cast
    rw [mul_one] at pairCap
    omega
  · have take := trip h
    rw [h] at forced ⊢
    have hh : 3≤n 2 := forced
    have pairCap := Int.mul_le_mul_of_nonneg_left (show (3:ℤ)≤(n 2:ℤ) by omega) wp
    have triCap := Int.mul_le_mul_of_nonneg_left (show (1:ℤ)≤(n 3:ℤ) by omega) wq
    push_cast
    rw [mul_one] at triCap
    have ec : w 1*3=3*w 1 := mul_comm _ _
    have f : w 2*3=3*w 2 := mul_comm _ _
    omega

#print axioms three_gate_joint_trace_budget
end UnionClosedBoundary
