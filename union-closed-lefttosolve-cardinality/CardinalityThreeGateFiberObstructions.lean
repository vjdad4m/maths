import CardinalityGateSecondMoment
import CardinalityPointTraceDecomposition
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

def framedGateScore (G : Finset V) (r : ℕ) (P : Finset V) : ℤ :=
  memberBlockScore G P + (r:ℤ)*gateImbalance G P

private theorem union_of_available_singletons (H : Finset (Finset V))
    (cl : ∀ A∈H,∀ B∈H,A∪B∈H) (P : Finset V) (pn : P.Nonempty)
    (single : ∀ x∈P, ({x}:Finset V)∈H) : P∈H := by
  classical
  induction P using Finset.induction_on with
  | empty => simp at pn
  | insert x P xp ih =>
    have xx := single x (mem_insert_self _ _)
    by_cases p : P=∅
    · simpa [p] using xx
    · have pp := ih (nonempty_iff_ne_empty.mpr p) (fun y hy => single y (mem_insert_of_mem hy))
      have h := cl {x} xx P pp
      simpa [singleton_union] using h

/-- Rank counts in a three-gate trace family have an exact linear
weighted score in the size of the exterior. -/
theorem three_gate_exact_framed_score
    (H : Finset (Finset V)) (T G : Finset V) (r : ℕ)
    (gT : G⊆T) (gcard : G.card=3) (tH : T∈H)
    (small : ∀ P∈H.erase T,P⊆G) :
    let E := H.erase T
    let n (k : ℕ) := (E.filter (fun P => P.card=k)).card
    (∑ P∈H,framedGateScore G r P) =
      3*((r:ℤ)+(T.card:ℤ)) -
      (if ∅∈E then 3*((r:ℤ)+1) else 0) -
      ((r:ℤ)+3)*(n 1:ℤ) +
      ((r:ℤ)+1)*(n 2:ℤ) +
      3*((r:ℤ)+3)*(n 3:ℤ) := by
  classical
  dsimp only
  let E := H.erase T
  let n (k : ℕ) := (E.filter (fun P => P.card=k)).card
  let a0 : ℤ := -3*((r:ℤ)+1)
  let a1 : ℤ := -((r:ℤ)+3)
  let a2 : ℤ := (r:ℤ)+1
  let a3 : ℤ := 3*((r:ℤ)+3)
  have entry (P : Finset V) (p : P∈E) :
      framedGateScore G r P =
        ((if P=∅ then a0 else 0)+(if P.card=1 then a1 else 0))+
          ((if P.card=2 then a2 else 0)+(if P.card=3 then a3 else 0)) := by
    have card := card_le_card (small P p)
    have pg : P∩G=P := inter_eq_left.mpr (small P p)
    rw [framedGateScore,memberBlockScore_formula,gateImbalance,pg,gcard]
    have cases : P.card=0 ∨ P.card=1 ∨ P.card=2 ∨ P.card=3 := by omega
    rcases cases with h|h|h|h
    · have emp := card_eq_zero.mp h
      simp [emp,a0]
      ring
    · have no : P≠∅ := card_pos.mp (by omega) |> nonempty_iff_ne_empty.mp
      simp [h,no,a1]
    · have no : P≠∅ := card_pos.mp (by omega) |> nonempty_iff_ne_empty.mp
      simp [h,no,a2]
      ring
    · have no : P≠∅ := card_pos.mp (by omega) |> nonempty_iff_ne_empty.mp
      simp [h,no,a3]
      ring
  have full : framedGateScore G r T=3*((r:ℤ)+(T.card:ℤ)) := by
    rw [framedGateScore,memberBlockScore_formula,gateImbalance,inter_eq_right.mpr gT,gcard]
    ring
  have moment (k : ℕ) (v : ℤ) :
      (∑ P∈E,if P.card=k then v else 0)=v*(n k:ℤ) := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    ring
  change (∑ P∈H,framedGateScore G r P) =
    3*((r:ℤ)+(T.card:ℤ)) -
      (if ∅∈E then 3*((r:ℤ)+1) else 0) -
      ((r:ℤ)+3)*(n 1:ℤ) + ((r:ℤ)+1)*(n 2:ℤ) + 3*((r:ℤ)+3)*(n 3:ℤ)
  rw [←sum_erase_add H _ tH,full]
  have e0 : (∑ P∈E,if P=∅ then a0 else 0)=(if ∅∈E then a0 else 0) := sum_ite_eq' _ _ _
  rw [sum_congr rfl entry,sum_add_distrib,sum_add_distrib,sum_add_distrib,e0,moment,moment,moment]
  dsimp only [a0,a1,a2,a3]
  split <;> ring

/-- Closure forces all two-element subsets of the singleton supports.
This holds even if the anchor is larger than the gate set. -/
theorem three_gate_forced_pairs
    (H : Finset (Finset V)) (T G : Finset V)
    (gT : G⊆T) (gcard : G.card=3) (small : ∀ P∈H.erase T,P⊆G)
    (cl : ∀ A∈H,∀ B∈H,A∪B∈H) :
    let E := H.erase T
    ((E.filter (fun P => P.card=1)).card).choose 2 ≤
      (E.filter (fun P => P.card=2)).card := by
  classical
  dsimp only
  let E := H.erase T
  let S := G.filter (fun x => ({x}:Finset V)∈E)
  let U := E.filter (fun P => P.card=1)
  let W := E.filter (fun P => P.card=2)
  have sc : U=S.image (fun x => ({x}:Finset V)) := by
    ext P
    constructor
    · intro p
      obtain ⟨pE,one⟩ := mem_filter.mp p
      obtain ⟨x,hx⟩ := card_eq_one.mp one
      have xx : x∈P := by rw [hx]; simp
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨small P pE xx,hx ▸ pE⟩,hx.symm⟩
    · rintro p
      obtain ⟨x,xS,rfl⟩ := mem_image.mp p
      exact mem_filter.mpr ⟨(mem_filter.mp xS).2,card_singleton _⟩
  have sCard : U.card=S.card := by
    rw [sc,card_image_of_injective]
    intro x y h
    exact singleton_inj.mp h
  have wp : S.powersetCard 2⊆W := by
    intro P p
    obtain ⟨ps,pc⟩ := mem_powersetCard.mp p
    have n : P.Nonempty := card_pos.mp (by omega)
    have h := union_of_available_singletons H cl P n
      (fun x xP => (mem_erase.mp (mem_filter.mp (ps xP)).2).2)
    have t : 3≤T.card := gcard ▸ card_le_card gT
    have ne : P≠T := by
      intro eq
      rw [eq] at pc
      omega
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,h⟩,pc⟩
  have q := card_le_card wp
  rw [card_powersetCard,←sCard] at q
  exact q

/-- Exactly the empty fibers with one isolated singleton or two singleton
traces and just their forced pair can fail the three-gate test. The
exterior must additionally exceed the displayed linear threshold. -/
theorem three_gate_negative_framed_score_iff
    (H : Finset (Finset V)) (T G : Finset V) (r : ℕ)
    (gT : G⊆T) (gcard : G.card=3) (tH : T∈H)
    (small : ∀ P∈H.erase T,P⊆G)
    (cl : ∀ A∈H,∀ B∈H,A∪B∈H) :
    let E := H.erase T
    let n (k : ℕ) := (E.filter (fun P => P.card=k)).card
    (∑ P∈H,framedGateScore G r P)<0 ↔
      ∅∈E ∧ n 3=0 ∧
        ((n 1=1 ∧ n 2=0 ∧ 3*T.card<r+6) ∨
         (n 1=2 ∧ n 2=1 ∧ 3*T.card<r+8)) := by
  classical
  dsimp only
  let E := H.erase T
  let n (k : ℕ) := (E.filter (fun P => P.card=k)).card
  have cap : n 1≤3 := by
    have h : E.filter (fun P => P.card=1)⊆G.powersetCard 1 := by
      intro P p
      obtain ⟨pe,one⟩ := mem_filter.mp p
      exact mem_powersetCard.mpr ⟨small P pe,one⟩
    have c := card_le_card h
    rw [card_powersetCard,gcard,Nat.choose_one_right] at c
    exact c
  have tc : 3≤T.card := gcard ▸ card_le_card gT
  have force := three_gate_forced_pairs H T G gT gcard small cl
  change (n 1).choose 2≤n 2 at force
  change (∑ P∈H,framedGateScore G r P)<0 ↔
    ∅∈E ∧ n 3=0 ∧
      ((n 1=1 ∧ n 2=0 ∧ 3*T.card<r+6) ∨
       (n 1=2 ∧ n 2=1 ∧ 3*T.card<r+8))
  rw [three_gate_exact_framed_score H T G r gT gcard tH small]
  change 3*((r:ℤ)+(T.card:ℤ)) -
      (if ∅∈E then 3*((r:ℤ)+1) else 0) -
      ((r:ℤ)+3)*(n 1:ℤ) + ((r:ℤ)+1)*(n 2:ℤ) +
      3*((r:ℤ)+3)*(n 3:ℤ)<0 ↔ _
  have pPos := Int.mul_nonneg (show (0:ℤ)≤(r:ℤ)+1 by omega) (Int.natCast_nonneg (n 2))
  have qPos := Int.mul_nonneg (show (0:ℤ)≤3*((r:ℤ)+3) by omega) (Int.natCast_nonneg (n 3))
  have sCap := Int.mul_le_mul_of_nonneg_left
    (show (n 1:ℤ)≤3 by omega) (show (0:ℤ)≤(r:ℤ)+3 by omega)
  constructor
  · intro neg
    have emp : ∅∈E := by
      by_contra he
      rw [if_neg he] at neg
      ring_nf at neg pPos qPos sCap
      omega
    rw [if_pos emp] at neg
    have q0 : n 3=0 := by
      by_contra hn
      have qCap := Int.mul_le_mul_of_nonneg_left
        (show (1:ℤ)≤(n 3:ℤ) by omega) (show (0:ℤ)≤3*((r:ℤ)+3) by omega)
      ring_nf at neg pPos qCap sCap
      omega
    have sp : n 2<n 1 := by
      by_contra! le
      have pCap := Int.mul_le_mul_of_nonneg_left
        (show (n 1:ℤ)≤(n 2:ℤ) by omega) (show (0:ℤ)≤(r:ℤ)+1 by omega)
      ring_nf at neg pCap qPos
      omega
    refine ⟨emp,q0,?_⟩
    have sCases : n 1=1 ∨ n 1=2 ∨ n 1=3 := by omega
    rcases sCases with h|h|h
    · have p0 : n 2=0 := by omega
      rw [h,p0,q0] at neg
      simp at neg
      omega
    · have w : 1≤n 2 := by
        rw [h] at force
        exact force
      have p1 : n 2=1 := by omega
      rw [h,p1,q0] at neg
      simp at neg
      omega
    · have w : 3≤n 2 := by
        rw [h] at force
        exact force
      omega
  · rintro ⟨emp,q0,⟨s,p,bound⟩|⟨s,p,bound⟩⟩
    · rw [if_pos emp,s,p,q0]
      simp
      omega
    · rw [if_pos emp,s,p,q0]
      simp
      omega

private theorem sum_signed_hits (G P : Finset V) :
    (∑ x∈G, if x∈P then (1:ℤ) else -1)=gateImbalance G P := by
  classical
  have e : G.filter (fun x => x∈P)=P∩G := by
    ext x
    simp [and_comm]
  calc
    _ = ∑ x∈G, (2*(if x∈P then (1:ℤ) else 0)-1) := by
      apply sum_congr rfl
      intro x _
      by_cases hx : x∈P <;> simp [hx]
    _ = _ := by
      rw [sum_sub_distrib,←mul_sum,sum_boole,e,sum_const,nsmul_eq_mul,gateImbalance]
      ring

theorem gate_aggregate_split_by_traces (F : Finset (Finset V)) (T G : Finset V) (gT : G⊆T) :
    (∑ x∈G,score F x)=
      ∑ R∈F.image (fun A => A\T),∑ P∈pointTraceFamily F T R,framedGateScore G R.card P := by
  classical
  have h (x : V) (xg : x∈G) :
      score F x=∑ R∈F.image (fun A => A\T),
        (score (pointTraceFamily F T R) x+(R.card:ℤ)*ordinaryBalance (pointTraceFamily F T R) x) :=
    score_eq_trace_fiber_sum F T x (gT xg)
  rw [sum_congr rfl h,sum_comm]
  apply sum_congr rfl
  intro R _
  unfold score ordinaryBalance framedGateScore
  simp only [mul_sum,←sum_add_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro P _
  rw [sum_add_distrib,←mul_sum,sum_signed_hits]
  rfl

/-- If all three gate points have negative score, some occupied fiber
has exactly one of the two listed exceptional rank patterns. -/
theorem counterexample_three_gate_has_exceptional_fiber
    (F : Finset (Finset V)) (T G : Finset V) (gT : G⊆T) (gcard : G.card=3)
    (tF : T∈F) (cl : ∀ A∈F,∀ B∈F,A∪B∈F)
    (small : ∀ A∈F, A∩T⊆G ∨ T⊆A)
    (neg : ∀ x∈G,score F x<0) :
    ∃ R∈F.image (fun A => A\T),
      let E := (pointTraceFamily F T R).erase T
      let n (k : ℕ) := (E.filter (fun P => P.card=k)).card
      ∅∈E ∧ n 3=0 ∧
        ((n 1=1 ∧ n 2=0 ∧ 3*T.card<R.card+6) ∨
         (n 1=2 ∧ n 2=1 ∧ 3*T.card<R.card+8)) := by
  classical
  have gn : G.Nonempty := card_pos.mp (by omega)
  have aggregate := sum_neg (fun x xg => neg x xg) gn
  rw [gate_aggregate_split_by_traces F T G gT] at aggregate
  have someNeg : ∃ R∈F.image (fun A => A\T),
      (∑ P∈pointTraceFamily F T R,framedGateScore G R.card P)<0 := by
    by_contra! none
    exact (not_lt_of_ge (sum_nonneg (fun R r => none R r))) aggregate
  obtain ⟨R,r,hr⟩ := someNeg
  let H := pointTraceFamily F T R
  have st : ∀ P∈H.erase T,P⊆G := by
    intro P p
    obtain ⟨ne,pH⟩ := mem_erase.mp p
    obtain ⟨A,a,eq⟩ := mem_image.mp pH
    obtain ⟨aF,_⟩ := mem_filter.mp a
    have h := (small A aF).resolve_right (fun sub => ne (eq.symm.trans (inter_eq_right.mpr sub)))
    exact eq ▸ h
  exact ⟨R,r,(three_gate_negative_framed_score_iff H T G R.card gT gcard
    (anchor_mem_pointTraceFamily F T R tF cl r) st (pointTraceFamily_closed F T R cl)).mp hr⟩

/-- A size bound that immediately rules out both exceptional fibers. -/
theorem cardinalityWeighted_three_gates_short_exterior
    (F : Finset (Finset V)) (T G : Finset V) (gT : G⊆T) (gcard : G.card=3)
    (tF : T∈F) (cl : ∀ A∈F,∀ B∈F,A∪B∈F)
    (small : ∀ A∈F, A∩T⊆G ∨ T⊆A)
    (short : ∀ A∈F, (A\T).card+8≤3*T.card) :
    ∃ x∈G,0≤score F x := by
  classical
  by_contra! h
  obtain ⟨R,r,_,_,ranks⟩ := counterexample_three_gate_has_exceptional_fiber F T G
    gT gcard tF cl small h
  obtain ⟨A,aF,eq⟩ := mem_image.mp r
  have bound : R.card+8≤3*T.card := eq ▸ short A aF
  obtain h|h := ranks <;> omega

#print axioms three_gate_exact_framed_score
#print axioms three_gate_forced_pairs
#print axioms three_gate_negative_framed_score_iff
#print axioms gate_aggregate_split_by_traces
#print axioms counterexample_three_gate_has_exceptional_fiber
#print axioms cardinalityWeighted_three_gates_short_exterior
end UnionClosedBoundary
