import CardinalityGraphIsolateBudget
import CardinalityPrivateEdgeBoard

namespace UnionClosedBoundary
open Finset
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

omit [DecidableEq V] in
theorem graph_omitted_subset (E : Finset V) (ends : V→Finset W) (S : Finset W) :
    graphOmittedEdges E ends S⊆E := filter_subset _ _

theorem graph_omitted_balance (E : Finset V) (ends : V→Finset W) (S : Finset W) :
    gateImbalance E (graphOmittedEdges E ends S)=
      (E.card:ℤ)-2*((E.filter (fun e => ends e⊆S)).card:ℤ) := by
  rw [gateImbalance,inter_eq_left.mpr (graph_omitted_subset E ends S)]
  have e := card_filter_add_card_filter_not (s:=E) (p:=fun e => ends e⊆S)
  change (E.filter (fun e => ends e⊆S)).card+(graphOmittedEdges E ends S).card=E.card at e
  omega

omit [DecidableEq V] in
theorem graph_uniform_missed_count (E : Finset V) (ends : V→Finset W) (T : Finset W)
    (p : ∀ e∈E,ends e⊆T ∧ (ends e).card=2) :
    (∑ S∈T.powerset,(E.filter (fun e => ends e⊆S)).card)=E.card*2^(T.card-2) := by
  classical
  have e (S : Finset W) : (E.filter (fun e => ends e⊆S)).card=
      ∑ e∈E,if ends e⊆S then (1:ℕ) else 0 := natCast_card_filter (R:=ℕ) _ _
  simp_rw [e]
  rw [sum_comm]
  have q (e : V) (he : e∈E) :
      (∑ S∈T.powerset,if ends e⊆S then (1:ℕ) else 0)=2^(T.card-2) := by
    rw [sum_boole,card_of_powerset_interval (ends e) T (p e he).1,(p e he).2]
    rfl
  rw [sum_congr rfl q,sum_const,Nat.nsmul_eq_mul]

theorem graph_uniform_ordinary (E : Finset V) (ends : V→Finset W) (T : Finset W)
    (p : ∀ e∈E,ends e⊆T ∧ (ends e).card=2) (t : 2≤T.card) :
    2*(∑ S∈T.powerset,gateImbalance E (graphOmittedEdges E ends S))=
      (E.card:ℤ)*(2:ℤ)^T.card := by
  have missed := graph_uniform_missed_count E ends T p
  have mi : (∑ S∈T.powerset,((E.filter (fun e => ends e⊆S)).card:ℤ))=
      (E.card:ℤ)*(2:ℤ)^(T.card-2) := by exact_mod_cast missed
  simp_rw [graph_omitted_balance E ends]
  rw [sum_sub_distrib,←mul_sum,mi,sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  have pow : (2:ℤ)^T.card=4*(2:ℤ)^(T.card-2) := by
    rw [show T.card=2+(T.card-2) by omega,pow_add]
    norm_num
  rw [pow]
  ring

theorem graph_score_pointwise (E A : Finset V) (sub : A⊆E) :
    memberBlockScore E A=gateImbalance E A*(A.card:ℤ)-((E.card:ℤ)-(A.card:ℤ)) := by
  rw [memberBlockScore_formula,gateImbalance,inter_eq_left.mpr sub]

theorem graph_score_affine_lower (E A : Finset V) (sub : A⊆E) :
    4*(2*(E.card:ℤ)+1)*gateImbalance E A-(4*(E.card:ℤ)+(E.card:ℤ)^2)≤
      8*memberBlockScore E A := by
  rw [graph_score_pointwise E A sub]
  let P : ℤ := E.card
  let K : ℤ := A.card
  have e : gateImbalance E A=2*K-P := by simp [gateImbalance,inter_eq_left.mpr sub,K,P]
  rw [e]
  change 4*(2*P+1)*(2*K-P)-(4*P+P^2)≤8*((2*K-P)*K-(P-K))
  nlinarith only [sq_nonneg (4*K-3*P)]

theorem graph_ordinary_upper (E A : Finset V) (sub : A⊆E) :
    gateImbalance E A≤(E.card:ℤ) := by
  rw [gateImbalance,inter_eq_left.mpr sub]
  have e := card_le_card sub
  omega

theorem graph_score_upper (E A : Finset V) (sub : A⊆E) :
    memberBlockScore E A≤(E.card:ℤ)^2 := by
  rw [graph_score_pointwise E A sub]
  have z : (A.card:ℤ)≤E.card := by exact_mod_cast card_le_card sub
  have d := Int.mul_le_mul_of_nonneg_right (graph_ordinary_upper E A sub) (Int.natCast_nonneg A.card)
  have c := Int.mul_le_mul_of_nonneg_left z (Int.natCast_nonneg E.card)
  rw [pow_two]
  omega

theorem graph_uniform_weighted (E : Finset V) (ends : V→Finset W) (T : Finset W)
    (p : ∀ e∈E,ends e⊆T ∧ (ends e).card=2) (t : 2≤T.card) (pe : 2≤E.card) :
    (E.card:ℤ)^2*(2:ℤ)^T.card≤
      4*(∑ S∈T.powerset,memberBlockScore E (graphOmittedEdges E ends S)) := by
  let P : ℤ := E.card
  let M := (2:ℤ)^T.card
  let D := ∑ S∈T.powerset,gateImbalance E (graphOmittedEdges E ends S)
  let Y := ∑ S∈T.powerset,memberBlockScore E (graphOmittedEdges E ends S)
  have eq : 2*D=P*M := graph_uniform_ordinary E ends T p t
  have point : ∀ S∈T.powerset,
      4*(2*P+1)*gateImbalance E (graphOmittedEdges E ends S)-(4*P+P^2)≤
        8*memberBlockScore E (graphOmittedEdges E ends S) :=
    fun S _ => graph_score_affine_lower E _ (graph_omitted_subset E ends S)
  have q := sum_le_sum point
  rw [sum_sub_distrib,←mul_sum,←mul_sum,sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat] at q
  change 4*(2*P+1)*D-M*(4*P+P^2)≤8*Y at q
  have e := congrArg (fun x => 2*(2*P+1)*x) eq
  have pz : 0≤P-2 := by
    have s : (2:ℤ)≤E.card := by exact_mod_cast pe
    omega
  have h := Int.mul_nonneg (Int.mul_nonneg (show 0≤P from Int.natCast_nonneg _) pz)
    (show 0≤M by unfold M; positivity)
  change P^2*M≤4*Y
  nlinarith only [q,e,h]

#print axioms graph_uniform_ordinary
#print axioms graph_uniform_weighted
end UnionClosedBoundary
