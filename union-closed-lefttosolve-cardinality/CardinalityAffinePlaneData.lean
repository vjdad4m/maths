import CardinalityRegularIncidence
import CardinalityStableMaskLift

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def affineMasks : Finset ℕ :=
  {15,51,60,85,90,102,105,150,153,165,170,195,204,240}

def affinePlaneSeeds : Finset (Finset (Fin 8)) := affineMasks.image (decodeSubset 8)

def affineRank (s : ℕ) : Finset (Finset (Fin 8)) :=
  (univ:Finset (Fin 8)).powersetCard s

/-- Joining one plane takes a rank-one, -two, or -three trace to
a five-element set if it includes that five-set's extra point. -/
def affinePort (A B : Finset (Fin 8)) : Prop :=
  ∃ Q∈affinePlaneSeeds,A∪Q=B

instance (A B : Finset (Fin 8)) : Decidable (affinePort A B) := by
  unfold affinePort
  infer_instance

private def affineMaskRank (s : ℕ) : Finset ℕ :=
  (range 256).filter (fun m => (decodeSubset 8 m).card=s)

private def affineMaskPort (m n : ℕ) : Prop :=
  n∈affineMasks.image (fun q => m ||| q)

private instance (m n : ℕ) : Decidable (affineMaskPort m n) := by
  unfold affineMaskPort
  infer_instance

private theorem affine_masks_bound : ∀ q∈affineMasks,q<256 := by decide

private theorem affine_rank_image (s : ℕ) : (affineMaskRank s).image (decodeSubset 8)=affineRank s := by
  ext A
  constructor
  · intro h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hm).2⟩
  · intro h
    have a : A∈(range (2^8)).image (decodeSubset 8) := by
      rw [decodeSubset_covers]
      exact mem_powerset.mpr (subset_univ _)
    obtain ⟨m,hm,e⟩ := mem_image.mp a
    exact mem_image.mpr ⟨m,mem_filter.mpr ⟨hm,e.symm ▸ (mem_powersetCard.mp h).2⟩,e⟩

private theorem affine_port_image (m n : ℕ) (hm : m<256) (hn : n<256) :
    affineMaskPort m n ↔ affinePort (decodeSubset 8 m) (decodeSubset 8 n) := by
  constructor
  · intro h
    obtain ⟨q,hq,e⟩ := mem_image.mp h
    exact ⟨_,mem_image_of_mem _ hq,by rw [←decodeSubset_or,e]⟩
  · rintro ⟨Q,hQ,e⟩
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hQ
    refine mem_image.mpr ⟨q,hq,?_⟩
    apply decodeSubset_inj_below 8 (Nat.or_lt_two_pow hm (affine_masks_bound q hq)) hn
    simpa only [decodeSubset_or] using e

private theorem affine_rank_count_transport (s : ℕ) (p : ℕ→Prop) (q : Finset (Fin 8)→Prop)
    [DecidablePred p] [DecidablePred q] (ok : ∀ n<256,p n↔q (decodeSubset 8 n)) :
    ((affineMaskRank s).filter p).card=((affineRank s).filter q).card := by
  have E : ((affineMaskRank s).filter p).image (decodeSubset 8)=(affineRank s).filter q := by
    rw [←affine_rank_image]
    ext A
    constructor
    · intro h
      obtain ⟨n,hn,rfl⟩ := mem_image.mp h
      obtain ⟨rs,pn⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_image_of_mem _ rs,(ok n (mem_range.mp (mem_filter.mp rs).1)).mp pn⟩
    · intro h
      obtain ⟨rA,qA⟩ := mem_filter.mp h
      obtain ⟨n,hn,rfl⟩ := mem_image.mp rA
      exact mem_image.mpr ⟨n,mem_filter.mpr ⟨hn,(ok n (mem_range.mp (mem_filter.mp hn).1)).mpr qA⟩,rfl⟩
  rw [←E,card_image_of_injOn]
  exact (decodeSubset_inj_below 8).mono (fun _ h => mem_range.mp (mem_filter.mp (mem_filter.mp h).1).1)

private theorem affine_upper_mask_cover :
    ∀ m∈range 256,6≤(decodeSubset 8 m).card→
      (affinePlaneSeeds.filter (·⊆decodeSubset 8 m)).biUnion id=decodeSubset 8 m := by decide

theorem affine_upper_cover :
    ∀ B : Finset (Fin 8),6≤B.card→(affinePlaneSeeds.filter (·⊆B)).biUnion id=B := by
  intro B h
  have a : B∈(range (2^8)).image (decodeSubset 8) := by
    rw [decodeSubset_covers]
    exact mem_powerset.mpr (subset_univ _)
  obtain ⟨m,hm,rfl⟩ := mem_image.mp a
  exact affine_upper_mask_cover m hm h

private theorem affine_mask_one_left :
    ∀ m∈affineMaskRank 1,((affineMaskRank 5).filter (affineMaskPort m)).card=7 := by decide
private theorem affine_mask_one_right :
    ∀ n∈affineMaskRank 5,((affineMaskRank 1).filter (fun m => affineMaskPort m n)).card=1 := by decide

theorem affine_incidence_one_left :
    ∀ A∈affineRank 1,((affineRank 5).filter (affinePort A)).card=7 := by
  intro A a
  rw [←affine_rank_image] at a
  obtain ⟨m,hm,rfl⟩ := mem_image.mp a
  rw [←affine_rank_count_transport 5 _ _ (fun n hn =>
    affine_port_image m n (mem_range.mp (mem_filter.mp hm).1) hn)]
  exact affine_mask_one_left m hm

theorem affine_incidence_one_right :
    ∀ B∈affineRank 5,((affineRank 1).filter (fun A => affinePort A B)).card=1 := by
  intro B b
  rw [←affine_rank_image] at b
  obtain ⟨n,hn,rfl⟩ := mem_image.mp b
  rw [←affine_rank_count_transport 1 _ _ (fun m hm =>
    affine_port_image m n hm (mem_range.mp (mem_filter.mp hn).1))]
  exact affine_mask_one_right n hn

private theorem affine_mask_two_left :
    ∀ m∈affineMaskRank 2,((affineMaskRank 5).filter (affineMaskPort m)).card=8 := by decide
private theorem affine_mask_two_right :
    ∀ n∈affineMaskRank 5,((affineMaskRank 2).filter (fun m => affineMaskPort m n)).card=4 := by decide

theorem affine_incidence_two_left :
    ∀ A∈affineRank 2,((affineRank 5).filter (affinePort A)).card=8 := by
  intro A a
  rw [←affine_rank_image] at a
  obtain ⟨m,hm,rfl⟩ := mem_image.mp a
  rw [←affine_rank_count_transport 5 _ _ (fun n hn =>
    affine_port_image m n (mem_range.mp (mem_filter.mp hm).1) hn)]
  exact affine_mask_two_left m hm

theorem affine_incidence_two_right :
    ∀ B∈affineRank 5,((affineRank 2).filter (fun A => affinePort A B)).card=4 := by
  intro B b
  rw [←affine_rank_image] at b
  obtain ⟨n,hn,rfl⟩ := mem_image.mp b
  rw [←affine_rank_count_transport 2 _ _ (fun m hm =>
    affine_port_image m n hm (mem_range.mp (mem_filter.mp hn).1))]
  exact affine_mask_two_right n hn

private theorem affine_mask_three_left :
    ∀ m∈affineMaskRank 3,((affineMaskRank 5).filter (affineMaskPort m)).card=6 := by decide
private theorem affine_mask_three_right :
    ∀ n∈affineMaskRank 5,((affineMaskRank 3).filter (fun m => affineMaskPort m n)).card=6 := by decide

theorem affine_incidence_three_left :
    ∀ A∈affineRank 3,((affineRank 5).filter (affinePort A)).card=6 := by
  intro A a
  rw [←affine_rank_image] at a
  obtain ⟨m,hm,rfl⟩ := mem_image.mp a
  rw [←affine_rank_count_transport 5 _ _ (fun n hn =>
    affine_port_image m n (mem_range.mp (mem_filter.mp hm).1) hn)]
  exact affine_mask_three_left m hm

theorem affine_incidence_three_right :
    ∀ B∈affineRank 5,((affineRank 3).filter (fun A => affinePort A B)).card=6 := by
  intro B b
  rw [←affine_rank_image] at b
  obtain ⟨n,hn,rfl⟩ := mem_image.mp b
  rw [←affine_rank_count_transport 3 _ _ (fun m hm =>
    affine_port_image m n hm (mem_range.mp (mem_filter.mp hn).1))]
  exact affine_mask_three_right n hn

theorem affine_rank_card (s : ℕ) : (affineRank s).card=(8:ℕ).choose s := by
  simp [affineRank]

#print axioms affine_upper_cover
#print axioms affine_incidence_three_right
end UnionClosedBoundary
