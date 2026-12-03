import TriameterTreeMatch
import CographPSD
import Mathlib.Tactic.FinCases

namespace MaximumMatchingAugment.TripleLeafTwoForcing
open SimpleGraph Finset
abbrev V := Fin 28
abbrev I := Fin 6
def center (i : I) : V := ⟨4+i.val,by have := i.isLt; omega⟩
def l (i : I) : V := ⟨10+3*i.val,by have := i.isLt; omega⟩
def m (i : I) : V := ⟨11+3*i.val,by have := i.isLt; omega⟩
def r (i : I) : V := ⟨12+3*i.val,by have := i.isLt; omega⟩
def leaves (i : I) : Finset V := {l i,m i,r i}
def parent (v : V) : V := ⟨
  if v.val<4 then v.val-1
  else if v.val<6 then 0
  else if v.val<8 then v.val-5
  else if v.val<10 then 3
  else 4+(v.val-10)/3,
  by have := v.isLt; split <;> (try split) <;> (try split) <;> (try split) <;> omega⟩

def E (a b : V) : Prop := (a.val<b.val ∧ parent b=a) ∨ (b.val<a.val ∧ parent a=b)
instance (a b : V) : Decidable (E a b) := by unfold E; infer_instance

def graph : SimpleGraph V where
  Adj := E
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨fun _ h=>by rcases h with h|h <;> omega⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel E)

private theorem parent_valid : ∀ a : V,a≠0 → graph.Adj a (parent a) ∧ (parent a).val<a.val := by decide
private theorem reachable_zero (a : V) : graph.Reachable a 0 := by
  by_cases z : a=0
  · subst a
    exact .rfl
  · have h := parent_valid a z
    exact h.1.reachable.trans (reachable_zero (parent a))
termination_by a.val
decreasing_by exact (parent_valid a z).2

theorem tree : graph.IsTree := by
  refine ⟨⟨fun a b=>(reachable_zero a).trans (reachable_zero b).symm⟩,?_⟩
  apply TriameterTreeMatch.acyclic_of_unique_lower
  intro v a b va vb al bl
  change E v a at va
  change E v b at vb
  rcases va with ⟨h,_⟩|⟨_,pa⟩
  · exact (not_lt_of_gt al h).elim
  · rcases vb with ⟨h,_⟩|⟨_,pb⟩
    · exact (not_lt_of_gt bl h).elim
    · exact pa.symm.trans pb

theorem max_degree : graph.maxDegree=4 := by decide
private theorem leaf_degree : ∀ i w v,v∈leaves i → (graph.Adj w v ↔ w=center i) := by decide
private theorem leaves_three : ∀ i,(leaves i).card=3 := by decide
private theorem leaves_disj : ∀ i j,i≠j → Disjoint (leaves i) (leaves j) := by decide

private theorem meets_leaves {S : Finset V} (force : CographPSD.Forces graph 2 S) (i : I) :
    ∃ a∈S,a∈leaves i := by
  classical
  by_contra! h
  let X := (univ:Finset V)\leaves i
  have stable : CographPSD.Stable graph 2 X := by
    intro w _ small a ha
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro ma
    have wc := (leaf_degree i w a ma).mp ((graph.mem_neighborFinset w a).mp ha)
    have incl : leaves i⊆(graph.neighborFinset w)\X := by
      intro b mb
      exact mem_sdiff.mpr ⟨(graph.mem_neighborFinset _ _).mpr ((leaf_degree i w b mb).mpr wc),
        fun bx=>(mem_sdiff.mp bx).2 mb⟩
    have cs := card_le_card incl
    rw [leaves_three] at cs
    omega
  have sub : S⊆X := fun a ha=>mem_sdiff.mpr ⟨mem_univ _,h a ha⟩
  have e := force X sub stable
  have z : l i∈X := by rw [e]; exact mem_univ _
  exact (mem_sdiff.mp z).2 (by simp [leaves])

theorem lower : 6≤CographPSD.forcingNumber graph 2 := by
  classical
  let P : Set ℕ := {n | ∃ S : Finset V,S.card=n ∧ CographPSD.Forces graph 2 S}
  have ptr : (univ:Finset V).card∈P :=
    ⟨univ,rfl,fun T h _=>eq_univ_of_forall (fun v=>h (mem_univ v))⟩
  obtain ⟨S,hS,force⟩ := Nat.sInf_mem (s:=P) ⟨_,ptr⟩
  change S.card=CographPSD.forcingNumber graph 2 at hS
  choose v vs vt using meets_leaves force
  let f (i : I) : S := ⟨v i,vs i⟩
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    have eq : v i=v j := congrArg Subtype.val e
    exact disjoint_left.mp (leaves_disj i j ne) (vt i) (by rw [eq]; exact vt j)
  have size := Fintype.card_le_of_injective f inj
  simpa only [Fintype.card_fin,Fintype.card_coe,hS] using size

theorem row5157_counterexample :
    graph.IsTree ∧ 4*graph.maxDegree≤3*CographPSD.forcingNumber graph 2 := by
  rw [max_degree]
  exact ⟨tree,by have h := lower; omega⟩

theorem row5142 {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (e : G.maxDegree=CographPSD.forcingNumber G 2) : ¬G.IsRegularOfDegree 3 := by
  intro c
  rw [c.maxDegree_eq,CographPSD.regular_k_forcing G c.degree_eq] at e
  omega

#print axioms row5157_counterexample
#print axioms row5142
end MaximumMatchingAugment.TripleLeafTwoForcing
