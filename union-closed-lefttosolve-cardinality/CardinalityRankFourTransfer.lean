import CardinalityRankFourOrbitData
import CardinalityTiedCommonTriples

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

def RankFourRelabellingCoverage : Prop :=
  ∀ a : ℕ, a<32768 → (decodeSubset 15 a).card=8 → ∃ w,RankFourCoverMatch a w

def RankFourWeightedLocalLaw : Prop :=
  ∀ k : ℕ,k<24 →
    ∃ u : Fin 6→ℕ,∃ i₀ : Fin 6,0<u i₀ ∧
      ∀ J : Finset (Finset (Fin 6)),(∀ A∈J,∀ B∈J,A∪B∈J) →
        (∀ A∈J,∀ C∈rankFourRootFamily (rankFourOrbitCode k),A∪C∈J) →
        (0≤∑ A∈J,maskWeightedIntrinsic u A) ∧ (0≤∑ A∈J,maskWeightedOrdinary u A)

/-- Label any eight distinct four-subsets of a six-point set by one
of the 24 finite local configurations. -/
theorem eight_four_members_orbit_of_cover
    (cover : RankFourRelabellingCoverage)
    (T : Finset V) (six : T.card=6) (S : Finset (Finset V))
    (sub : S⊆T.powersetCard 4) (eight : S.card=8) :
    ∃ k<24,∃ e : Fin 6↪V,((univ:Finset (Fin 6)).map e)=T ∧
      ∀ A∈rankFourRootFamily (rankFourOrbitCode k),A.map e∈S := by
  classical
  let f : Fin 6 ≃ ↥T := Fintype.equivOfCardEq (by simpa using six.symm)
  let e : Fin 6↪V := ⟨fun i => (f i).val,fun i j h => f.injective (Subtype.ext h)⟩
  have top : ((univ:Finset (Fin 6)).map e)=T := by
    ext x
    constructor
    · intro m
      obtain ⟨i,_,rfl⟩ := mem_map.mp m
      exact (f i).property
    · intro xT
      exact mem_map.mpr ⟨f.symm ⟨x,xT⟩,mem_univ _,congrArg Subtype.val (f.apply_symm_apply ⟨x,xT⟩)⟩
  let m (i : Fin 15) := (rankFourRoot i).map e
  let W := (univ:Finset (Fin 15)).filter (fun i => m i∈S)
  have eq : W.image m=S := by
    ext A
    constructor
    · intro h
      obtain ⟨i,iw,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp iw).2
    · intro h
      obtain ⟨aT,ac⟩ := mem_powersetCard.mp (sub h)
      have am : A⊆(univ:Finset (Fin 6)).map e := top.symm ▸ aT
      obtain ⟨J,jU,jm⟩ := preimage_subset_of_map e univ A am
      have jC : J.card=4 := by rw [←card_map e,jm]; exact ac
      have root : J∈(univ:Finset (Fin 15)).image rankFourRoot := by
        rw [rankFourRoot_full]
        exact mem_powersetCard.mpr ⟨jU,jC⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp root
      have mi : m i∈S := by
        change (rankFourRoot i).map e∈S
        rwa [jm]
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,mi⟩,jm⟩
  have inj : Set.InjOn m (↑W : Set (Fin 15)) :=
    fun i _ j _ same => rankFourRoot_injective (map_injective e same)
  have w8 : W.card=8 := by
    rw [←card_image_of_injOn inj,eq,eight]
  have full : W∈(range (2^15)).image (decodeSubset 15) := by
    rw [decodeSubset_covers]
    exact mem_powerset.mpr (subset_univ _)
  obtain ⟨a,aa,ar⟩ := mem_image.mp full
  have dA : (decodeSubset 15 a).card=8 := ar.symm ▸ w8
  obtain ⟨c,matchData⟩ := cover a (mem_range.mp aa) dA
  let k := c/262144
  let p (i : Fin 6) := rankFourPerm (c%262144) i
  change k<24 ∧ (∀ i j : Fin 6,p i=p j→i=j) ∧
    (rankFourRootFamily (rankFourOrbitCode k)).image (fun A => A.image p)=rankFourRootFamily a at matchData
  obtain ⟨kb,pi,pc⟩ := matchData
  let l : Fin 6↪Fin 6 := ⟨p,fun x y => pi x y⟩
  have li : (univ:Finset (Fin 6)).map l=univ :=
    eq_of_subset_of_card_le (subset_univ _) (by simp)
  refine ⟨k,kb,l.trans e,?_,?_⟩
  · rw [←map_map,li,top]
  · intro A am
    have ap : A.image p∈rankFourRootFamily a := pc ▸ mem_image_of_mem _ am
    unfold rankFourRootFamily at ap
    rw [ar] at ap
    obtain ⟨i,iw,same⟩ := mem_image.mp ap
    have find : m i∈S := (mem_filter.mp iw).2
    have mapped : A.map l=rankFourRoot i := (map_eq_image l A).trans same.symm
    rw [←map_map,mapped]
    exact find

/-- Eight distinct four-element members on a six-point support
force a weighted witness, irrespective of exterior points. -/
theorem cardinalityWeighted_eight_four_members_on_six_of_certificates
    (cover : RankFourRelabellingCoverage) (orbits : RankFourWeightedLocalLaw)
    (F : Finset (Finset V)) (T : Finset V) (six : T.card=6)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F)
    (dense : 8≤((T.powersetCard 4).filter (·∈F)).card) :
    ∃ x∈T,0≤score F x := by
  classical
  obtain ⟨S,sub,eight⟩ := exists_subset_card_eq dense
  obtain ⟨k,kb,e,top,root⟩ := eight_four_members_orbit_of_cover cover T six S
    (sub.trans (filter_subset _ _)) eight
  obtain ⟨u,i₀,pos,law⟩ := orbits k kb
  rw [←top]
  exact weighted_witness_from_forced_local_sets F e
    (rankFourRootFamily (rankFourOrbitCode k)) u i₀ pos cl
    (fun A h => (mem_filter.mp (sub (root A h))).2) law

/-- The same local forcing with arbitrary, possibly unequal tied
blocks instead of individual coordinates. -/
theorem cardinalityWeighted_eight_four_tied_members_on_six_of_certificates
    (cover : RankFourRelabellingCoverage) (orbits : RankFourWeightedLocalLaw)
    (F : Finset (Finset V)) (T : Finset V) (six : T.card=6)
    (B : V→Finset V) (rep : ∀ x∈T,x∈B x) (dis : (↑T : Set V).PairwiseDisjoint B)
    (cl : ∀ A∈F,∀ C∈F,A∪C∈F)
    (tied : ∀ A∈F,∀ x∈T,(x∈A→B x⊆A) ∧ (x∉A→Disjoint A (B x)))
    (dense : 8≤((T.powersetCard 4).filter (fun A => A.biUnion B∈F)).card) :
    ∃ x∈T,0≤score F x := by
  classical
  obtain ⟨S,sub,eight⟩ := exists_subset_card_eq dense
  obtain ⟨k,kb,e,top,root⟩ := eight_four_members_orbit_of_cover cover T six S
    (sub.trans (filter_subset _ _)) eight
  obtain ⟨u,i₀,pos,law⟩ := orbits k kb
  have on (i : Fin 6) : e i∈T := top ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have forced (A : Finset (Fin 6)) (a : A∈rankFourRootFamily (rankFourOrbitCode k)) :
      A.biUnion (fun i => B (e i))∈F := by
    rw [←biUnion_map_block]
    exact (mem_filter.mp (sub (root A a))).2
  have dd : (Set.univ : Set (Fin 6)).PairwiseDisjoint (fun i => B (e i)) :=
    fun i _ j _ ne => dis (on i) (on j) (fun h => ne (e.injective h))
  obtain ⟨i,ok⟩ := weighted_witness_from_forced_tied_blocks F (fun i => B (e i)) e
    (fun i => rep (e i) (on i)) dd (rankFourRootFamily (rankFourOrbitCode k)) u i₀ pos cl
    (fun A a i => tied A a (e i) (on i)) forced law
  exact ⟨e i,on i,ok⟩

#print axioms eight_four_members_orbit_of_cover
#print axioms cardinalityWeighted_eight_four_members_on_six_of_certificates
#print axioms cardinalityWeighted_eight_four_tied_members_on_six_of_certificates
end UnionClosedBoundary
