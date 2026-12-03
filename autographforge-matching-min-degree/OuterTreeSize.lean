import OuterConnectedCatalogue

namespace OuterTreeSize
open SimpleGraph MatchingTotal Finset
open MaximumMatchingAugment.NonplanarOrderRowsFurther
open MaximumMatchingAugment.OuterConnectedIndependence (dominates_card_bound)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem chooseMin (valid : ∃ D,OuterConnected G D) :
    ∃ D : Finset V,D.card=outerNumber G ∧ OuterConnected G D := by
  obtain ⟨D,h⟩ := valid
  apply Nat.sInf_mem (s:={n | ∃ D : Finset V,D.card=n ∧ OuterConnected G D})
  exact ⟨D.card,D,rfl,h⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem attach_unique {D : Finset V} (tr : G.IsTree)
    (connected : (G.induce {v | v∉D}).Connected)
    {a b d : V} (aD : a∉D) (bD : b∉D) (dD : d∈D)
    (da : G.Adj d a) (db : G.Adj d b) : b=a := by
  let R : Set V := {v | v∉D}
  let x : R := ⟨a,aD⟩
  let y : R := ⟨b,bD⟩
  let f : G.induce R →g G := ⟨Subtype.val,fun h=>h⟩
  obtain ⟨p,hp⟩ := (connected x y).exists_isPath
  have pm : (p.map f).IsPath := hp.map (show Function.Injective f from fun _ _ h=>Subtype.ext h)
  have absent : d∉(p.map f).support := by
    intro ht
    rw [Walk.support_map,List.mem_map] at ht
    obtain ⟨z,_,e⟩ := ht
    have eq : z.val=d := e
    exact z.prop (eq.symm ▸ dD)
  have path : (Walk.cons da (p.map f)).IsPath := pm.cons absent
  have supp : b∈(Walk.cons da (p.map f)).support :=
    (Walk.end_mem_support _)
  have eq := tr.isAcyclic.eq_snd_of_adj_start path db supp
  simpa using eq

omit [DecidableRel G.Adj] in
theorem tree_bound {D : Finset V} (tr : G.IsTree) (ok : OuterConnected G D) :
    Fintype.card V≤2*D.card := by
  classical
  have u (a : (Dᶜ : Finset V)) : ∃ d : D,G.Adj d.val a.val := by
    obtain ⟨d,h,e⟩ := (ok.1 a.val).resolve_left (mem_compl.mp a.prop)
    exact ⟨⟨d,h⟩,e.symm⟩
  choose f hf using u
  have inj : Function.Injective f := by
    intro a b eq
    apply Subtype.ext
    have e : G.Adj (f a).val b.val := eq.symm ▸ hf b
    exact (attach_unique G tr ok.2 (mem_compl.mp a.prop) (mem_compl.mp b.prop)
      (f a).prop (hf a) e).symm
  have sz := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_coe,card_compl] at sz
  have d := card_le_univ D
  omega

omit [DecidableRel G.Adj] in
theorem row5335 [Fintype G.edgeSet] (valid : ∃ D,OuterConnected G D)
    (h : 2*outerNumber G<G.edgeFinset.card+1) : ¬G.IsTree := by
  intro t
  obtain ⟨D,r,ok⟩ := chooseMin G valid
  have n := tree_bound G t ok
  have e := t.card_edgeFinset
  omega

theorem row5353 (valid : ∃ D,OuterConnected G D)
    (h : 6*outerNumber G<G.edgeFinset.card) : ¬∀ a,G.degree a≤3 := by
  intro cap
  obtain ⟨D,r,ok⟩ := chooseMin G valid
  have k := dominates_card_bound G cap ok.1
  rw [card_compl] at k
  have q : ∑ v : V,G.degree v≤3*Fintype.card V := by
    calc _ ≤ ∑ _v : V,(3:ℕ) := sum_le_sum (fun v _=>cap v)
         _ = _ := by simp [Nat.mul_comm]
  rw [G.sum_degrees_eq_twice_card_edges] at q
  have d := card_le_univ D
  omega

theorem row5352 (valid : ∃ D,OuterConnected G D)
    (h : 6*outerNumber G<G.edgeFinset.card) : ¬G.IsRegularOfDegree 3 :=
  fun cubic=>row5353 G valid h (fun a=>(cubic a).le)

#print axioms row5335
#print axioms row5352
#print axioms row5353
end OuterTreeSize
