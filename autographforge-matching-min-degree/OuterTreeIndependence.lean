import OuterTreeSize

namespace OuterTreeIndependence
open SimpleGraph MatchingTotal Finset
open MaximumMatchingAugment.NonplanarOrderRowsFurther
open private chooseMin attach_unique from OuterTreeSize

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)

omit [Fintype V] in
theorem independence_bound {D : Finset V} (tr : G.IsTree) (ok : OuterConnected G D) :
    G.indepNum≤D.card := by
  classical
  obtain ⟨I,hi⟩ := G.exists_isNIndepSet_indepNum
  have candidate (v : (I\D : Finset V)) : ∃ w : (D\I : Finset V),G.Adj w.val v.val := by
    obtain ⟨i,d⟩ := mem_sdiff.mp v.prop
    obtain ⟨w,wd,e⟩ := (ok.1 v.val).resolve_left d
    have wi : w∉I := fun h=>hi.isIndepSet i h e.ne e
    exact ⟨⟨w,mem_sdiff.mpr ⟨wd,wi⟩⟩,e.symm⟩
  choose f hf using candidate
  have inj : Function.Injective f := by
    intro a b q
    apply Subtype.ext
    have e : G.Adj (f a).val b.val := q.symm ▸ hf b
    exact (attach_unique G tr ok.2 (mem_sdiff.mp a.prop).2 (mem_sdiff.mp b.prop).2
      (mem_sdiff.mp (f a).prop).1 (hf a) e).symm
  have sz := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_coe] at sz
  have one := card_sdiff_add_card_inter I D
  have two := card_sdiff_add_card_inter D I
  rw [hi.card_eq,inter_comm] at one
  omega

omit [Fintype V] in
theorem row5364 (valid : ∃ D,OuterConnected G D)
    (h : outerNumber G<G.indepNum) : ¬G.IsTree := by
  intro t
  obtain ⟨D,s,ok⟩ := chooseMin G valid
  have le := independence_bound G t ok
  omega

theorem row5390 [Fintype G.edgeSet] (valid : ∃ D,OuterConnected G D)
    (h : 2*outerNumber G≤G.edgeFinset.card) : ¬G.IsTree :=
  OuterTreeSize.row5335 G valid (by omega)

#print axioms row5364
#print axioms row5390
end OuterTreeIndependence
