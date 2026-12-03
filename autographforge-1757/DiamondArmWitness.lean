import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! Central vertex with three identical two-diamond arms, capped by subdivided K₄. -/
namespace DiamondArmWitness
open Finset SimpleGraph
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option linter.style.haveILetI false

abbrev V := Fin 40

private def localEdges : List (ℕ×ℕ) :=
  [(0,1),(0,2),(1,2),(1,3),(2,3),(3,4),
   (4,5),(4,6),(5,6),(5,7),(6,7),(7,8),
   (8,9),(8,10),(9,11),(9,12),(10,11),(10,12),(11,12)]

private def arm (v : V) : ℕ := (v.val-1)/13
private def loc (v : V) : ℕ := (v.val-1)%13
private def arc (u v : V) : Bool :=
  if u.val=0 then decide (v.val>0 ∧ loc v=0)
  else if v.val=0 then decide (loc u=0)
  else decide (arm u=arm v) && (localEdges.contains (loc u,loc v) || localEdges.contains (loc v,loc u))

private theorem symm_arc : ∀ u v : V,arc u v=arc v u := by decide +kernel
private theorem irref_arc : ∀ u : V,arc u u=false := by decide +kernel

def graph : SimpleGraph V where
  Adj u v := arc u v=true
  symm := ⟨fun u v h=>(symm_arc u v).symm.trans h⟩
  loopless := ⟨fun u h=>Bool.false_ne_true ((irref_arc u).symm.trans h)⟩

instance : DecidableRel graph.Adj := fun u v=>inferInstanceAs (Decidable (arc u v=true))

theorem cubic : ∀ v : V,graph.degree v=3 := by decide +kernel

private theorem descent : ∀ v : V,v≠0→∃ u : V,u<v ∧ graph.Adj v u := by decide +kernel

theorem connected : graph.Connected := by
  have r (n : ℕ) : ∀ v : V,v.val=n→ graph.Reachable (0:V) v := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v vn
      by_cases zero : v=0
      · subst v
        exact .rfl
      · obtain ⟨u,uv,vu⟩ := descent v zero
        have ul : u.val<n := by exact vn ▸ uv
        exact (ih u.val ul u rfl).trans vu.symm.reachable
  exact ⟨fun u v=>(r u.val u rfl).symm.trans (r v.val v rfl)⟩

private def cliqueCodes : List ℕ := [0,0,0,1,1,2,2,2,4,3,4,3,3]
private def code (v : V) : Fin 16 :=
  ⟨if v.val=0 then 0 else 1+5*arm v+cliqueCodes[loc v]!,by
    have non : ∀ w : V, (if w.val=0 then 0 else 1+5*arm w+cliqueCodes[loc w]!)<16 := by decide +kernel
    exact non v⟩

private theorem code_cliques : ∀ a b : V,a≠b→code a=code b→ graph.Adj a b := by decide +kernel

theorem independence_le_sixteen : graph.indepNum≤16 := by
  obtain ⟨A,hA⟩ := graph.exists_isNIndepSet_indepNum
  let f (a : A) : Fin 16 := code a.val
  have inj : Function.Injective f := by
    intro a b eq
    apply Subtype.ext
    by_contra ne
    exact hA.isIndepSet a.prop b.prop ne (code_cliques a.val b.val ne eq)
  have le := Fintype.card_le_of_injective f inj
  rwa [Fintype.card_coe,Fintype.card_fin,hA.card_eq] at le

private def indepWitness : Finset V := {37,36,34,31,29,24,23,21,18,16,11,10,8,5,3,0}

private theorem indep_check : ∀ x y : V,
    x∈indepWitness → y∈indepWitness → x≠y → ¬graph.Adj x y := by decide +kernel

theorem independence_eq_sixteen : graph.indepNum=16 := by
  have I : graph.IsIndepSet (indepWitness : Set V) :=
    fun _ x _ y h=>indep_check _ _ x y h
  have l := I.card_le_indepNum
  have exact : indepWitness.card=16 := by decide +kernel
  rw [exact] at l
  exact le_antisymm independence_le_sixteen l

#print axioms independence_eq_sixteen
#print axioms cubic
#print axioms connected
#print axioms independence_le_sixteen
end DiamondArmWitness
