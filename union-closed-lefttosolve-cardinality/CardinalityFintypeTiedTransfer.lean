import CardinalityTiedLocalTransfer

namespace UnionClosedBoundary
open Finset
variable {V I W : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq W] [Fintype I]

def finiteWeightedOrdinary (u : I→ℕ) (A : Finset I) : ℤ :=
  ∑ i : I,(u i:ℤ)*(if i∈A then 1 else -1)

def finiteWeightedIntrinsic (u : I→ℕ) (A : Finset I) : ℤ :=
  ∑ i : I,(u i:ℤ)*contribution i A

omit [Fintype I] [DecidableEq I] [DecidableEq W] in
theorem blocks_biUnion_map (e : W↪I) (B : I→Finset V) (A : Finset W) :
    (A.map e).biUnion B=A.biUnion (fun x => B (e x)) := by
  classical
  ext z
  constructor
  · intro m
    obtain ⟨i,inA,zB⟩ := mem_biUnion.mp m
    obtain ⟨a,aA,rfl⟩ := mem_map.mp inA
    exact mem_biUnion.mpr ⟨a,aA,zB⟩
  · intro m
    obtain ⟨i,inA,zB⟩ := mem_biUnion.mp m
    exact mem_biUnion.mpr ⟨e i,mem_map.mpr ⟨i,inA,rfl⟩,zB⟩

/-- Transfer for a local configuration indexed by any finite type. -/
theorem weighted_witness_from_finite_tied_board
    (F : Finset (Finset V)) (B : I→Finset V) (rep : I→V)
    (repIn : ∀ i,rep i∈B i)
    (dis : (Set.univ : Set I).PairwiseDisjoint B)
    (M Board : Finset (Finset I)) (u : I→ℕ) (w : I) (pos : 0<u w)
    (cl : ∀ A∈F,∀ C∈F,A∪C∈F)
    (tied : ∀ A∈F,∀ i,(rep i∈A→B i⊆A) ∧ (rep i∉A→Disjoint A (B i)))
    (forced : ∀ I₀∈M,I₀.biUnion B∈F)
    (admissible : ∀ A∈F,((univ:Finset I).filter (fun i => rep i∈A))∈Board)
    (law : ∀ J : Finset (Finset I),J⊆Board→
      (∀ A∈J,∀ C∈J,A∪C∈J) → (∀ A∈J,∀ C∈M,A∪C∈J) →
      (0≤∑ A∈J,finiteWeightedIntrinsic u A) ∧ (0≤∑ A∈J,finiteWeightedOrdinary u A)) :
    ∃ i : I,0≤score F (rep i) := by
  classical
  let k := Fintype.card I
  let e : Fin k ≃ I := (Fintype.equivFin I).symm
  let fromFin (A : Finset (Fin k)) := A.map e.toEmbedding
  let toFin (A : Finset I) := A.map e.symm.toEmbedding
  let M' := M.image toFin
  let Board' := Board.image toFin
  let u' : Fin k→ℕ := fun i => u (e i)
  have toFrom (A : Finset (Fin k)) : toFin (fromFin A)=A := by
    unfold toFin fromFin
    ext i
    simp only [mem_map,Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨y,⟨j,ja,rfl⟩,eq⟩
      rw [e.symm_apply_apply] at eq
      exact eq ▸ ja
    · intro h
      exact ⟨e i,⟨i,h,rfl⟩,e.symm_apply_apply i⟩
  have fromTo (A : Finset I) : fromFin (toFin A)=A := by
    unfold toFin fromFin
    ext i
    simp only [mem_map,Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨y,⟨j,ja,rfl⟩,eq⟩
      rw [e.apply_symm_apply] at eq
      exact eq ▸ ja
    · intro h
      exact ⟨e.symm i,⟨i,h,rfl⟩,e.apply_symm_apply i⟩
  have fromCl (A C : Finset (Fin k)) : fromFin (A∪C)=fromFin A∪fromFin C :=
    map_union A C
  have size (A : Finset (Fin k)) : (fromFin A).card=A.card := card_map _
  have memEq (A : Finset (Fin k)) (i : Fin k) : e i∈fromFin A↔i∈A := by
    change e.toEmbedding i∈A.map e.toEmbedding↔_
    simp
  have ord (A : Finset (Fin k)) : maskWeightedOrdinary u' A=finiteWeightedOrdinary u (fromFin A) := by
    unfold maskWeightedOrdinary finiteWeightedOrdinary
    rw [←e.sum_comp (fun i => (u i:ℤ)*(if i∈fromFin A then 1 else -1))]
    apply sum_congr rfl
    intro i _
    simp only [u',memEq]
  have wt (A : Finset (Fin k)) : maskWeightedIntrinsic u' A=finiteWeightedIntrinsic u (fromFin A) := by
    unfold maskWeightedIntrinsic finiteWeightedIntrinsic
    rw [←e.sum_comp (fun i => (u i:ℤ)*contribution i (fromFin A))]
    apply sum_congr rfl
    intro i _
    simp only [u',contribution,memEq,size]
  have pM (A : Finset (Fin k)) (m : A∈M') : fromFin A∈M := by
    obtain ⟨B,b,rfl⟩ := mem_image.mp m
    rwa [fromTo]
  have d : (Set.univ : Set (Fin k)).PairwiseDisjoint (fun i => B (e i)) :=
    fun i _ j _ ne => dis (Set.mem_univ _) (Set.mem_univ _) (fun q => ne (e.injective q))
  have pf : 0<u' (e.symm w) := by simpa [u'] using pos
  have forcedF : ∀ A∈M',A.biUnion (fun i => B (e i))∈F := by
    intro A a
    have q := forced (fromFin A) (pM A a)
    change (A.map e.toEmbedding).biUnion B∈F at q
    rwa [blocks_biUnion_map] at q
  have guardF : ∀ A∈F,((univ:Finset (Fin k)).filter (fun i => rep (e i)∈A))∈Board' := by
    intro A a
    let Q := (univ:Finset I).filter (fun i => rep i∈A)
    have q : Q∈Board := admissible A a
    apply mem_image.mpr
    refine ⟨Q,q,?_⟩
    have same : fromFin ((univ:Finset (Fin k)).filter (fun i => rep (e i)∈A))=Q := by
      ext i
      calc
        _ ↔ e (e.symm i)∈fromFin ((univ:Finset (Fin k)).filter (fun i => rep (e i)∈A)) := by
          rw [e.apply_symm_apply]
        _ ↔ (e.symm i)∈((univ:Finset (Fin k)).filter (fun i => rep (e i)∈A)) := memEq _ _
        _ ↔ _ := by simp [Q]
    rw [←same,toFrom]
  have lawF : ∀ J : Finset (Finset (Fin k)),J⊆Board'→
      (∀ A∈J,∀ C∈J,A∪C∈J) → (∀ A∈J,∀ C∈M',A∪C∈J) →
      (0≤∑ A∈J,maskWeightedIntrinsic u' A) ∧ (0≤∑ A∈J,maskWeightedOrdinary u' A) := by
    intro J j jcl js
    let H := J.image fromFin
    have jH : H⊆Board := by
      intro A a
      obtain ⟨P,p,rfl⟩ := mem_image.mp a
      obtain ⟨Q,q,rfl⟩ := mem_image.mp (j p)
      rwa [fromTo]
    have hCl : ∀ A∈H,∀ C∈H,A∪C∈H := by
      intro A a C c
      obtain ⟨P,p,rfl⟩ := mem_image.mp a
      obtain ⟨Q,q,rfl⟩ := mem_image.mp c
      exact mem_image.mpr ⟨P∪Q,jcl P p Q q,fromCl P Q⟩
    have hSt : ∀ A∈H,∀ C∈M,A∪C∈H := by
      intro A a C c
      obtain ⟨P,p,rfl⟩ := mem_image.mp a
      refine mem_image.mpr ⟨P∪toFin C,js P p _ (mem_image_of_mem _ c),?_⟩
      rw [fromCl,fromTo]
    obtain ⟨wx,ox⟩ := law H jH hCl hSt
    have inj : Set.InjOn fromFin (↑J : Set (Finset (Fin k))) := by
      intro A _ C _ z
      have v := congrArg toFin z
      rwa [toFrom,toFrom] at v
    unfold H at wx ox
    rw [sum_image inj] at wx ox
    exact ⟨(by simpa only [wt] using wx),(by simpa only [ord] using ox)⟩

  obtain ⟨i,good⟩ := weighted_witness_from_forced_tied_blocks_of_board F (fun i => B (e i))
    (fun i => rep (e i)) (fun i => repIn _) d M' Board' u' (e.symm w) pf cl
    (fun A a i => tied A a (e i)) forcedF guardF lawF
  exact ⟨e i,good⟩

#print axioms weighted_witness_from_finite_tied_board
end UnionClosedBoundary
