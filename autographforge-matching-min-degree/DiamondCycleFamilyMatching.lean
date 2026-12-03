import DiamondCycleFamily

namespace MaximumMatchingAugment.DiamondCycleFamily
open SimpleGraph Finset MatchingTotal
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private def layer {t : ℕ} (a : Fin t) : W ↪ V t :=
  ⟨fun b=>(a,b),fun _ _ h=>congrArg Prod.snd h⟩

private theorem next_ne {t : ℕ} (large : 2≤t) (a : Fin t) : next a≠a := by
  intro eq
  have x := congrArg Fin.val eq
  have y := a.isLt
  change (if a.val+1<t then a.val+1 else 0)=a.val at x
  split at x <;> omega

private theorem prev_ne {t : ℕ} (large : 2≤t) (a : Fin t) : prev a≠a := by
  intro eq
  exact next_ne large a ((congrArg next eq.symm).trans (next_prev a))

private theorem local_degree (a : W) :
    localGraph.degree a=if a=0 ∨ a=9 then 2 else 3 := by
  fin_cases a <;> decide

private theorem adj_spec {t : ℕ} (a b : V t) :
    (graph t).Adj a b ↔ (a.1=b.1 ∧ localGraph.Adj a.2 b.2) ∨
      (a.2=9 ∧ b=(next a.1,0)) ∨ (a.2=0 ∧ b=(prev a.1,9)) := by
  constructor
  · intro e
    rcases e with (⟨same,loc⟩|⟨x,y,z⟩)|(⟨same,loc⟩|⟨x,y,z⟩)
    · exact Or.inl ⟨same,Or.inl loc⟩
    · exact Or.inr (Or.inl ⟨x,Prod.ext z y⟩)
    · exact Or.inl ⟨same.symm,Or.inr loc⟩
    · exact Or.inr (Or.inr ⟨y,Prod.ext ((congrArg prev z).trans (prev_next _)).symm x⟩)
  · intro h
    rcases h with ⟨same,loc|loc⟩|⟨p,q⟩|⟨p,q⟩
    · exact Or.inl (Or.inl ⟨same,loc⟩)
    · exact Or.inr (Or.inl ⟨same.symm,loc⟩)
    · exact Or.inl (Or.inr ⟨p,congrArg Prod.snd q,congrArg Prod.fst q⟩)
    · refine Or.inr (Or.inr ⟨congrArg Prod.snd q,p,?_⟩)
      rw [q,next_prev]

theorem cubic (t : ℕ) (large : 2≤t) : (graph t).IsRegularOfDegree 3 := by
  intro a
  classical
  let A := (localGraph.neighborFinset a.2).map (layer a.1)
  let B : Finset (V t) :=
    if a.2=9 then {(next a.1,0)} else if a.2=0 then {(prev a.1,9)} else ∅
  have e : (graph t).neighborFinset a=A∪B := by
    ext z
    rw [mem_neighborFinset,adj_spec,mem_union]
    have first : z∈A ↔ a.1=z.1 ∧ localGraph.Adj a.2 z.2 := by
      constructor
      · intro h
        obtain ⟨b,hb,hz⟩ := mem_map.mp h
        change (a.1,b)=z at hz
        have h1 := congrArg (fun x : V t=>x.1) hz
        have h2 := congrArg (fun x : V t=>x.2) hz
        exact ⟨h1,h2 ▸ (localGraph.mem_neighborFinset _ _).mp hb⟩
      · rintro ⟨hz,e⟩
        exact mem_map.mpr ⟨z.2,(localGraph.mem_neighborFinset _ _).mpr e,Prod.ext hz rfl⟩
    rw [first]
    by_cases hz : a.2=9
    · have h0 : a.2≠0 := by rw [hz]; decide
      simp [B,hz,h0]
    · by_cases h0 : a.2=0 <;> simp [B,hz,h0]
  have dis : Disjoint A B := disjoint_left.mpr (fun z hz hB=>by
    obtain ⟨b,_,hA⟩ := mem_map.mp hz
    change (a.1,b)=z at hA
    have eA := congrArg (fun x : V t=>x.1) hA
    by_cases h9 : a.2=9
    · have eB : z=(next a.1,0) := by simpa [B,h9] using hB
      exact next_ne large a.1 ((congrArg Prod.fst eB).symm.trans eA.symm)
    · by_cases h0 : a.2=0
      · have eB : z=(prev a.1,9) := by simpa [B,h9,h0] using hB
        exact prev_ne large a.1 ((congrArg Prod.fst eB).symm.trans eA.symm)
      · simp [B,h9,h0] at hB)
  rw [←card_neighborFinset_eq_degree,e,card_union_of_disjoint dis]
  unfold A
  rw [card_map,card_neighborFinset_eq_degree,local_degree]
  by_cases h9 : a.2=9
  · simp [B,h9]
  · by_cases h0 : a.2=0 <;> simp [B,h9,h0]

private def pat : Fin 4 → Finset W := ![{2,3},{4,7},{5,8},{9,11}]
private theorem pat_inj (a b : Fin 4) : pat a=pat b → a=b := by
  fin_cases a <;> fin_cases b <;> decide
private theorem pat_nonempty (a : Fin 4) : (pat a).Nonempty := by
  fin_cases a <;> decide
private theorem pat_disj : ∀ a b : Fin 4,a≠b → Disjoint (pat a) (pat b) := by decide
private theorem pat_edge (a : Fin 4) :
    ∃ x y,localGraph.Adj x y ∧ pat a={x,y} := by
  fin_cases a
  · exact ⟨2,3,by decide,rfl⟩
  · exact ⟨4,7,by decide,rfl⟩
  · exact ⟨5,8,by decide,rfl⟩
  · exact ⟨9,11,by decide,rfl⟩
private theorem pat_hit (a : W) : ∀ b,localGraph.Adj a b → ∃ p,(a∈pat p ∨ b∈pat p) := by
  fin_cases a <;> decide

private def lifted {t : ℕ} (i : Fin t × Fin 4) : Finset (V t) :=
  (pat i.2).map (layer i.1)
def witness (t : ℕ) : Family (V t) := univ.image lifted

private theorem lifted_inj {t : ℕ} : Function.Injective (lifted (t:=t)) := by
  intro a b e
  obtain ⟨w,hw⟩ := pat_nonempty a.2
  have h : (a.1,w)∈lifted b := e ▸ mem_map_of_mem (layer a.1) hw
  obtain ⟨z,_,eq⟩ := mem_map.mp h
  change (b.1,z)=(a.1,w) at eq
  have same := congrArg (fun x : V t=>x.1) eq
  change b.1=a.1 at same
  have P : pat a.2=pat b.2 := by
    unfold lifted at e
    rw [same] at e
    exact (Finset.map_injective (layer a.1)) e
  exact Prod.ext same.symm (pat_inj _ _ P)

theorem witness_card (t : ℕ) : (witness t).card=4*t := by
  rw [witness,card_image_of_injective _ lifted_inj,card_univ,Fintype.card_prod]
  simp [Nat.mul_comm]

private theorem member_lifted (i : Fin t) (p : Fin 4) {a : W} (h : a∈pat p) :
    (i,a)∈lifted (i,p) := mem_map_of_mem (layer i) h

theorem witness_maximal (t : ℕ) : MaxMatching (edges (graph t)) (witness t) := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hp
    obtain ⟨x,y,u,e⟩ := pat_edge j
    have h : (graph t).Adj (i,x) (i,y) := (adj_spec _ _).mpr (Or.inl ⟨rfl,u⟩)
    apply (edge_iff' (graph t) _).mpr
    refine ⟨_,_,h,?_⟩
    simp [lifted,e,layer] <;> rfl
  · intro p hp q hq pq
    obtain ⟨⟨i,k⟩,_,rfl⟩ := mem_image.mp hp
    obtain ⟨⟨j,l⟩,_,rfl⟩ := mem_image.mp hq
    refine disjoint_left.mpr ?_
    intro z z₁ z₂
    obtain ⟨a,ma,e₁⟩ := mem_map.mp z₁
    obtain ⟨b,mb,e₂⟩ := mem_map.mp z₂
    have eq := e₁.trans e₂.symm
    have h : i=j := congrArg Prod.fst eq
    have h' : a=b := congrArg Prod.snd eq
    subst j b
    have hk : k≠l := fun kl=>pq (by rw [kl])
    exact disjoint_left.mp (pat_disj k l hk) ma mb
  · intro p hp
    obtain ⟨⟨i,a⟩,⟨j,b⟩,x,rfl⟩ := (edge_iff' (graph t) _).mp hp
    have hit (z : V t) (p : Fin 4) (hz : z∈({(i,a),(j,b)}:Finset (V t))) (h : z.2∈pat p) :
        ∃ s∈witness t,¬Disjoint ({(i,a),(j,b)}:Finset (V t)) s :=
      ⟨lifted (z.1,p),mem_image_of_mem _ (mem_univ _),
        not_disjoint_iff.mpr ⟨z,hz,member_lifted z.1 p h⟩⟩
    rcases (adj_spec _ _).mp x with ⟨_,h⟩|⟨h,_⟩|⟨_,h⟩
    · obtain ⟨p,e|e⟩ := pat_hit a b h
      · exact hit (i,a) p (by simp) e
      · exact hit (j,b) p (by simp) e
    · exact hit (i,a) 3 (by simp) (by change a=9 at h; change a∈pat 3; rw [h]; decide)
    · have eq : b=9 := congrArg Prod.snd h
      exact hit (j,b) 3 (by simp) (by change b∈pat 3; rw [eq]; decide)

theorem family_counterexample (t : ℕ) (large : 2≤t) :
    (graph t).Connected ∧ (graph t).IsRegularOfDegree 3 ∧
      ∃ M,MaxMatching (edges (graph t)) M ∧ M.card=4*t ∧
        M.card+t/2≤MatchingMetricBase.radius (graph t) := by
  have h := radius_lower t (by omega)
  refine ⟨connected t (by omega),cubic t large,witness t,witness_maximal t,witness_card t,?_⟩
  rw [witness_card]
  omega

#print axioms cubic
#print axioms witness_maximal
#print axioms family_counterexample
end MaximumMatchingAugment.DiamondCycleFamily
