import SubTotalSlater
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace MaximumMatchingAugment.CliqueSubTotalOrders
open Finset SimpleGraph SubTotalSlater
abbrev V := Fin 20

def modeEdge (tail : Bool) (a b : V) : Prop :=
  a≠b ∧ ((a.val<4 ∧ b.val<4) ∨
    if tail then
      (a=0 ∧ b=4) ∨ (b=0 ∧ a=4) ∨
        (4≤a.val ∧ 4≤b.val ∧ (a.val+1=b.val ∨ b.val+1=a.val))
    else 4≤a.val ∧ 4≤b.val ∧ a.val/2=b.val/2)
instance (tail : Bool) (a b : V) : Decidable (modeEdge tail a b) := by
  unfold modeEdge
  infer_instance

def graph (tail : Bool) : SimpleGraph V where
  Adj := modeEdge tail
  symm := ⟨by cases tail <;> decide⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩
instance (tail : Bool) : DecidableRel (graph tail).Adj := inferInstanceAs (DecidableRel (modeEdge tail))

theorem has_K4 (tail : Bool) : ¬(graph tail).CliqueFree 4 := by
  intro h
  have e : (graph tail).IsNClique 4 ({0,1,2,3}:Finset V) := by
    cases tail <;> decide
  exact h _ e

private theorem to_earlier : ∀ a : V,a=0 ∨ ∃ b,(graph true).Adj a b ∧ b.val<a.val := by decide
private theorem reaches (v : V) : (graph true).Reachable v 0 := by
  rcases to_earlier v with rfl|⟨b,e,l⟩
  · exact .rfl
  · exact e.reachable.trans (reaches b)
termination_by v.val

theorem connected_tail : (graph true).Connected :=
  ⟨fun a b=>(reaches a).trans (reaches b).symm⟩

private def extra (tail : Bool) (a : V) : ℕ :=
  if tail then if a=0 then 2 else if a.val<4 then 1 else 0
  else if a.val<4 then 2 else 0

private theorem deg_cap (tail : Bool) :
    ∀ a,(graph tail).degree a≤(if tail then 2 else 1)+extra tail a := by
  cases tail <;> decide

private theorem extra_sum (tail : Bool) :
    (∑ a : V,extra tail a)=(if tail then 5 else 8) := by cases tail <;> decide

private theorem min_witness (tail : Bool) : Defined (graph tail) := by
  cases tail <;> unfold Defined SubTotalWitness <;> decide

theorem sub_bound (tail : Bool) :
    Fintype.card V≤(if tail then 2 else 1)*subTotalNumber (graph tail)+(if tail then 5 else 8) := by
  let Q : Set ℕ := {n | ∃ D : Finset V,D.card=n ∧ SubTotalWitness (graph tail) D}
  have ex : Q.Nonempty := ⟨_,univ,rfl,min_witness tail⟩
  obtain ⟨S,hs,h⟩ := Nat.sInf_mem (s:=Q) ex
  have E := sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun v _ _=>Nat.zero_le (extra tail v))
  rw [extra_sum] at E
  have f := sum_le_sum (s:=S) (f:=fun a=>(graph tail).degree a)
    (g:=fun a=>(if tail then 2 else 1)+extra tail a) (fun a _=>deg_cap tail a)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at f
  change Fintype.card V≤∑ a∈S,(graph tail).degree a at h
  change S.card=subTotalNumber (graph tail) at hs
  rw [Nat.mul_comm,hs] at f
  omega

theorem row5263_counterexample :
    (graph true).Connected ∧ ¬(graph true).CliqueFree 4 ∧
      Fintype.card V+2<3*subTotalNumber (graph true) := by
  have h := sub_bound true
  simp only [ite_true,Fintype.card_fin] at h ⊢
  exact ⟨connected_tail,has_K4 true,by omega⟩

theorem rows5272_5273_counterexample :
    ¬(graph false).CliqueFree 4 ∧ Fintype.card V<2*subTotalNumber (graph false) := by
  have h := sub_bound false
  simp only [Bool.false_eq_true,ite_false,one_mul,Fintype.card_fin] at h ⊢
  exact ⟨has_K4 false,by omega⟩

#print axioms row5263_counterexample
#print axioms rows5272_5273_counterexample
end MaximumMatchingAugment.CliqueSubTotalOrders
