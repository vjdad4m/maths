import TriameterTreeMatch
import CherryForcing
import Mathlib.Data.Fin.VecNotation

namespace MaximumMatchingAugment.TreeCherryZeroForcing
open SimpleGraph Finset
set_option maxHeartbeats 4500000
set_option maxRecDepth 25000

abbrev V := Fin 22

def parent : V → V := ![0,0,1,2,0,0,1,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9]
def E (a b : V) : Prop := (a<b ∧ parent b=a) ∨ (b<a ∧ parent a=b)
instance (a b : V) : Decidable (E a b) := by unfold E; infer_instance

def graph : SimpleGraph V where
  Adj := E
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨fun v=>by simp [E]⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel E)

private theorem parent_data : ∀ v : V,v≠0 → graph.Adj v (parent v) ∧ (parent v).val < v.val := by decide

private theorem to_root (v : V) : graph.Reachable v 0 := by
  induction e : v.val using Nat.strong_induction_on generalizing v with
  | h k ih =>
    by_cases q : v=0
    · subst v
      exact .rfl
    obtain ⟨a,b⟩ := parent_data v q
    exact a.reachable.trans (ih (parent v).val (e ▸ b) (parent v) rfl)

theorem tree : graph.IsTree := by
  refine ⟨⟨fun a b=>(to_root a).trans (to_root b).symm⟩,?_⟩
  apply TriameterTreeMatch.acyclic_of_unique_lower
  intro v a b va vb al bl
  change E v a at va
  change E v b at vb
  rcases va with ⟨h,_⟩|⟨_,pa⟩
  · exact (not_lt_of_gt al h).elim
  rcases vb with ⟨h,_⟩|⟨_,pb⟩
  · exact (not_lt_of_gt bl h).elim
  exact pa.symm.trans pb

theorem max_degree : graph.maxDegree=3 := by
  have max : ∀ v,graph.degree v≤3 := by decide +kernel
  have got : graph.degree (0:V)=3 := by decide
  exact (graph.maxDegree_le_of_forall_degree_le _ max).antisymm
    (got ▸ graph.degree_le_maxDegree (0:V))

def left (i : Fin 6) : V := ⟨10+2*i.val,by have := i.isLt; omega⟩
def right (i : Fin 6) : V := ⟨11+2*i.val,by have := i.isLt; omega⟩
def twigs (i : Fin 6) : Finset V := {left i,right i}

private theorem twin_adj : ∀ i w,graph.Adj w (left i) ↔ graph.Adj w (right i) := by decide +kernel
private theorem twin_ne : ∀ i,left i≠right i := by decide
private theorem twigs_dis : ∀ i j,i≠j → Disjoint (twigs i) (twigs j) := by decide

theorem every_forcing_set_hits_cherry {S : Finset V} (hs : CherryForcing.Forces graph S) (i : Fin 6) :
    ∃ v∈S,v∈twigs i := by
  classical
  by_contra! h
  let X : Set V := {v | v∉twigs i}
  have incl : (S : Set V)⊆X := fun v hv=>h v hv
  have stable : CherryForcing.Stable graph X := by
    intro a ha b ab hrest
    change b∉twigs i
    intro hb
    rcases (show b=left i ∨ b=right i by simpa [twigs] using hb) with rfl|rfl
    · have r := (twin_adj i a).mp ab
      exact hrest _ r (twin_ne i).symm (by simp [twigs])
    · have l := (twin_adj i a).mpr ab
      exact hrest _ l (twin_ne i) (by simp [twigs])
  exact hs X incl stable (left i) (by simp [twigs])

theorem forcing_lower {S : Finset V} (hs : CherryForcing.Forces graph S) : 6≤S.card := by
  classical
  choose v vs vt using every_forcing_set_hits_cherry hs
  let embed (i : Fin 6) : S := ⟨v i,vs i⟩
  have einj : Function.Injective embed := by
    intro i j h
    by_contra ne
    have e : v i=v j := congrArg Subtype.val h
    exact disjoint_left.mp (twigs_dis i j ne) (vt i) (by rw [e]; exact vt j)
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective embed einj

noncomputable def zeroForcingNumber : ℕ := sInf {n | ∃ S : Finset V,
  S.card=n ∧ CherryForcing.Forces graph S}

theorem zf_lower : 6≤zeroForcingNumber := by
  classical
  have ex : {n | ∃ S : Finset V,S.card=n ∧ CherryForcing.Forces graph S}.Nonempty :=
    ⟨_,univ,rfl,fun _ h _ v=>h (mem_univ v)⟩
  obtain ⟨S,hS,f⟩ := Nat.sInf_mem ex
  unfold zeroForcingNumber
  rw [←hS]
  exact forcing_lower f

theorem row5109_counterexample : graph.IsTree ∧ 2*graph.maxDegree<zeroForcingNumber+1 := by
  have h := zf_lower
  exact ⟨tree,by rw [max_degree]; omega⟩

#print axioms row5109_counterexample
end MaximumMatchingAugment.TreeCherryZeroForcing
