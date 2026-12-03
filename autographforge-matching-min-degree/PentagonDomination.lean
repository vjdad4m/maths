import MatchingTotal
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace MaximumMatchingAugment.PentagonDomination
open SimpleGraph Finset MatchingTotal

abbrev I := Fin 3
abbrev J := Fin 5
abbrev V := I × J
def inner (a b : J) : Prop :=
  a.val+1=b.val ∨ b.val+1=a.val ∨ (a=0 ∧ b=4) ∨ (b=0 ∧ a=4)
instance (a b : J) : Decidable (inner a b) := by unfold inner; infer_instance

def E (a b : V) : Prop := (a.1=b.1 ∧ inner a.2 b.2) ∨
    (a.1≠b.1 ∧ a.2=0 ∧ b.2=0)
instance (a b : V) : Decidable (E a b) := by unfold E; infer_instance

def graph : SimpleGraph V where
  Adj := E
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel E)

private theorem reach_root : ∀ a : V,a=(0,0) ∨ graph.Adj a (0,0) ∨
    (∃ b,graph.Adj a b ∧ graph.Adj b (0,0)) ∨
    ∃ b c,graph.Adj a b ∧ graph.Adj b c ∧ graph.Adj c (0,0) := by decide
theorem connected : graph.Connected := by
  have P (a : V) : graph.Reachable a (0,0) := by
    rcases reach_root a with rfl|e|⟨b,e,f⟩|⟨b,c,e,f,g⟩
    · exact .rfl
    · exact e.reachable
    · exact e.reachable.trans f.reachable
    · exact e.reachable.trans (f.reachable.trans g.reachable)
  exact ⟨fun a b=>(P a).trans (P b).symm⟩

theorem even_degree : ∀ v,Even (graph.degree v) := by decide

private theorem private_support : ∀ i (a b : V),a.1=i → a.2≠0 →
    (a=b ∨ graph.Adj a b) → b.1=i := by decide

private theorem single_misses : ∀ i (b : V),b.1=i →
    ∃ a : V,a.1=i ∧ a.2≠0 ∧ a≠b ∧ ¬graph.Adj a b := by decide

private theorem local_two {S : Finset V} (D : Dominates graph S) (i : I) :
    2≤(S.filter (fun v=>v.1=i)).card := by
  let T := S.filter (fun v=>v.1=i)
  have pick (a : V) (ai : a.1=i) (a0 : a.2≠0) : ∃ b∈T,a=b ∨ graph.Adj a b := by
    rcases D a with h|⟨b,m,e⟩
    · exact ⟨a,mem_filter.mpr ⟨h,ai⟩,Or.inl rfl⟩
    · exact ⟨b,mem_filter.mpr ⟨m,private_support i a b ai a0 (Or.inr e)⟩,Or.inr e⟩
  obtain ⟨x,xp,_⟩ := pick (i,1) rfl (by change (1:J)≠0; decide)
  have pos := card_pos.mpr ⟨x,xp⟩
  change 2≤T.card
  by_contra! less
  obtain ⟨b,eq⟩ := card_eq_one.mp (show T.card=1 by omega)
  have bm : b∈T := eq ▸ mem_singleton_self b
  obtain ⟨a,ai,a0,ne,na⟩ := single_misses i b (mem_filter.mp bm).2
  obtain ⟨c,cm,k⟩ := pick a ai a0
  rw [eq,mem_singleton] at cm
  subst c
  exact k.elim ne na

theorem domination_lower : 6≤dominationNumber graph := by
  let Q : Set ℕ := {n | ∃ S : Finset V,Dominates graph S ∧ S.card=n}
  have ex : Q.Nonempty := ⟨_,univ,fun v=>Or.inl (mem_univ v),rfl⟩
  obtain ⟨S,hs,h⟩ := Nat.sInf_mem (s:=Q) ex
  have f := sum_card_fiberwise_eq_card_filter S (univ:Finset I) (fun v=>v.1)
  simp only [mem_univ,filter_true] at f
  have u := sum_le_sum (s:=(univ:Finset I)) (f:=fun _=>2)
    (g:=fun j=>(S.filter (fun v=>v.1=j)).card) (fun i _=>local_two hs i)
  rw [f,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,Nat.cast_id] at u
  change S.card=dominationNumber graph at h
  omega

private def seeds : Finset V := univ.filter (fun v=>v.2=0 ∨ v.2=2)
theorem domination_exact : dominationNumber graph=6 := by
  apply le_antisymm _ domination_lower
  have w : Dominates graph seeds := by unfold Dominates; decide
  exact Nat.sInf_le ⟨seeds,w,by decide⟩

theorem row5262_counterexample :
    graph.Connected ∧ (∀ v,Even (graph.degree v)) ∧
      Fintype.card V+2<3*dominationNumber graph := by
  exact ⟨connected,even_degree,by rw [domination_exact]; decide⟩

#print axioms domination_exact
#print axioms row5262_counterexample
end MaximumMatchingAugment.PentagonDomination
