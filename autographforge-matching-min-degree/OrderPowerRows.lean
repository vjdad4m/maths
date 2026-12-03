import EulerianTrianglePower

namespace MaximumMatchingAugment.OrderPowerRows
open SimpleGraph Finset
open TreeCherryZeroForcing (Observed power)

namespace TreeTriples
open EulerianTrianglePower (V center left right patch pair)
def E (a b : V) : Prop :=
  (a.val<5 ∧ b.val<5 ∧ (a.val+1=b.val ∨ b.val+1=a.val)) ∨
  ∃ i : Fin 5,(a=center i ∧ b∈pair i) ∨ (b=center i ∧ a∈pair i)
instance (a b : V) : Decidable (E a b) := by unfold E; infer_instance

def graph : SimpleGraph V where
  Adj := E
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel E)

private theorem parent_exists : ∀ a : V,a=0 ∨ ∃ b,graph.Adj a b ∧ b.val<a.val := by decide
private theorem reach_zero (a : V) : graph.Reachable a 0 := by
  rcases parent_exists a with rfl|⟨b,e,l⟩
  · exact .rfl
  · exact e.reachable.trans (reach_zero b)
termination_by a.val
theorem tree : graph.IsTree := by
  refine ⟨⟨fun a b=>(reach_zero a).trans (reach_zero b).symm⟩,?_⟩
  apply TriameterTreeMatch.acyclic_of_unique_lower
  exact (by decide : ∀ v a b : V,graph.Adj v a → graph.Adj v b →
    a.val<v.val → b.val<v.val → a=b)

private theorem pair_ngb : ∀ i w v,v∈pair i → (graph.Adj v w ↔ w=center i) := by decide
private theorem pair_ne : ∀ i a,a∈pair i → ∃ b∈pair i,b≠a := by decide
private theorem pair_sub : ∀ i,pair i⊆patch i := by decide
private theorem patch_disj : ∀ i j,i≠j → Disjoint (patch i) (patch j) := by decide

private theorem misses_pair {S : Finset V} (i : Fin 5) (d : Disjoint S (patch i))
    {a : V} (obs : Observed graph S a) : a∉pair i := by
  induction obs with
  | @root a ha => exact fun hm=>disjoint_left.mp d ha (pair_sub i hm)
  | @neighbor a b hb e =>
    intro h
    have e' := (pair_ngb i b a h).mp e
    exact disjoint_left.mp d hb (by rw [e']; simp [patch])
  | @force a b e ob all ihb ih =>
    intro h
    obtain ⟨c,hc,cn⟩ := pair_ne i a h
    have bEq := (pair_ngb i b a h).mp e
    have edge : graph.Adj b c := ((pair_ngb i b c hc).mpr bEq).symm
    exact ih c edge cn hc

theorem power_lower : 5≤power graph := by
  classical
  have ex : {n | ∃ S : Finset V,n=S.card ∧ ∀ v,Observed graph S v}.Nonempty :=
    ⟨_,univ,rfl,fun _=>Observed.root (mem_univ _)⟩
  obtain ⟨S,hs,h⟩ := Nat.sInf_mem ex
  have hit (i : Fin 5) : ∃ a∈S,a∈patch i := by
    by_contra! no
    apply misses_pair i (disjoint_left.mpr no) (h (left i))
    simp [pair]
  choose a seed localMem using hit
  let f (i : Fin 5) : S := ⟨a i,seed i⟩
  have inj : Function.Injective f := by
    intro x y he
    by_contra ne
    have eq : a x=a y := congrArg Subtype.val he
    exact Finset.disjoint_left.mp (patch_disj x y ne) (localMem x) (eq.symm ▸ localMem y)
  have size := Fintype.card_le_of_injective f inj
  rwa [Fintype.card_fin,Fintype.card_coe,←hs] at size

theorem rows5255_5257_counterexample : graph.IsTree ∧ graph.Connected ∧
    2*Fintype.card V+3<7*power graph := by
  refine ⟨tree,tree.connected,?_⟩
  have h := power_lower
  rw [Fintype.card_fin]
  omega

end TreeTriples

theorem row5256_counterexample :
    EulerianTrianglePower.graph.Connected ∧
      (∀ v,Even (EulerianTrianglePower.graph.degree v)) ∧
      2*Fintype.card EulerianTrianglePower.V+3<7*power EulerianTrianglePower.graph := by
  refine ⟨EulerianTrianglePower.connected,EulerianTrianglePower.even_degrees,?_⟩
  rw [EulerianTrianglePower.power_exact]
  decide

#print axioms TreeTriples.rows5255_5257_counterexample
#print axioms row5256_counterexample
end MaximumMatchingAugment.OrderPowerRows
