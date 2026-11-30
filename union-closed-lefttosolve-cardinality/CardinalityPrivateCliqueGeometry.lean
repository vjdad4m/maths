import CardinalityPrivateCliqueArithmetic
import CardinalityThreeGateFiberObstructions
import Mathlib.Data.Finset.Sum

namespace UnionClosedBoundary
open Finset

abbrev CliqueEdge (n : ℕ) := ↥((univ : Finset (Fin n)).powersetCard 2)
abbrev CliqueCoordinate (n : ℕ) := Fin n ⊕ CliqueEdge n

def cliqueTouched (n : ℕ) (S : Finset (Fin n)) : Finset (CliqueEdge n) :=
  univ.filter (fun e => (e.val∩S).Nonempty)

def cliqueState (n : ℕ) (S U : Finset (Fin n)) : Finset (CliqueCoordinate n) :=
  U.disjSum (cliqueTouched n S)

def cliquePrivateSet (n : ℕ) : Finset (CliqueCoordinate n) :=
  (∅ : Finset (Fin n)).disjSum (univ : Finset (CliqueEdge n))

def cliqueGateSet (n : ℕ) : Finset (CliqueCoordinate n) :=
  (univ : Finset (Fin n)).disjSum (∅ : Finset (CliqueEdge n))

def cliqueGenerator (n : ℕ) (i : Fin n) : Finset (CliqueCoordinate n) :=
  cliqueState n {i} {i}

def cliqueModule (n : ℕ) : Finset (Finset (CliqueCoordinate n)) :=
  (univ : Finset (Fin n)).image (cliqueGenerator n)

def cliqueBoard (n : ℕ) : Finset (Finset (CliqueCoordinate n)) :=
  (((univ : Finset (Fin n)).powerset).sigma (fun S =>
    (univ : Finset (Fin n)).powerset.filter (S⊆·))).image
      (fun p => cliqueState n p.1 p.2)

@[simp] theorem clique_state_gate (n : ℕ) (S U : Finset (Fin n)) (i : Fin n) :
    Sum.inl i∈cliqueState n S U ↔ i∈U := by simp [cliqueState]

@[simp] theorem clique_state_edge (n : ℕ) (S U : Finset (Fin n)) (e : CliqueEdge n) :
    Sum.inr e∈cliqueState n S U ↔ (e.val∩S).Nonempty := by simp [cliqueState,cliqueTouched]

theorem clique_state_union (n : ℕ) (S U P Q : Finset (Fin n)) :
    cliqueState n S U∪cliqueState n P Q=cliqueState n (S∪P) (U∪Q) := by
  ext z
  cases z with
  | inl i => simp
  | inr e =>
    simp only [mem_union,clique_state_edge,Finset.Nonempty,mem_inter]
    constructor
    · rintro (⟨x,xe,xs⟩|⟨x,xe,xp⟩)
      · exact ⟨x,xe,Or.inl xs⟩
      · exact ⟨x,xe,Or.inr xp⟩
    · rintro ⟨x,xe,xm⟩
      rcases xm with m|m
      · exact Or.inl ⟨x,xe,m⟩
      · exact Or.inr ⟨x,xe,m⟩

theorem clique_mem_board (n : ℕ) (A : Finset (CliqueCoordinate n)) :
    A∈cliqueBoard n ↔ ∃ S U : Finset (Fin n),S⊆U ∧ cliqueState n S U=A := by
  constructor
  · intro a
    obtain ⟨p,h,e⟩ := mem_image.mp a
    exact ⟨p.1,p.2,(mem_filter.mp (mem_sigma.mp h).2).2,e⟩
  · rintro ⟨S,U,s,e⟩
    exact mem_image.mpr ⟨⟨S,U⟩,mem_sigma.mpr ⟨mem_powerset.mpr (subset_univ _),
      mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),s⟩⟩,e⟩

theorem clique_private_card (n : ℕ) : (cliquePrivateSet n).card=n.choose 2 := by
  simp [cliquePrivateSet,CliqueEdge]

theorem clique_touched_card (n : ℕ) (S : Finset (Fin n)) :
    ((cliqueTouched n S).card:ℤ)=cliquePrivatePresent n S.card := by
  classical
  let E' := (univ : Finset (CliqueEdge n)).filter (fun e => ¬(e.val∩S).Nonempty)
  let R := (univ:Finset (Fin n))\S
  have sub (e : CliqueEdge n) : ¬(e.val∩S).Nonempty ↔ e.val⊆R := by
    constructor
    · intro h x xe
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      exact fun xs => h ⟨x,mem_inter.mpr ⟨xe,xs⟩⟩
    · intro h hit
      obtain ⟨x,xh⟩ := hit
      obtain ⟨a,b⟩ := mem_inter.mp xh
      exact (mem_sdiff.mp (h a)).2 b
  have img : E'.image Subtype.val=R.powersetCard 2 := by
    ext A
    constructor
    · intro a
      obtain ⟨e,eb,rfl⟩ := mem_image.mp a
      exact mem_powersetCard.mpr ⟨(sub e).mp (mem_filter.mp eb).2,(mem_powersetCard.mp e.property).2⟩
    · intro a
      obtain ⟨s,sc⟩ := mem_powersetCard.mp a
      let e : CliqueEdge n := ⟨A,mem_powersetCard.mpr ⟨subset_univ _,sc⟩⟩
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,(sub e).mpr s⟩,rfl⟩
  have miss : E'.card=(n-S.card).choose 2 := by
    rw [←card_image_of_injOn Subtype.val_injective.injOn,img,card_powersetCard,
      card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have sumParts := card_filter_add_card_filter_not (s := (univ : Finset (CliqueEdge n)))
    (p := fun e => (e.val∩S).Nonempty)
  change (cliqueTouched n S).card+E'.card=(univ:Finset (CliqueEdge n)).card at sumParts
  have whole : (univ:Finset (CliqueEdge n)).card=n.choose 2 := by simp [CliqueEdge]
  rw [miss,whole] at sumParts
  unfold cliquePrivatePresent cliquePrivateMissing
  omega

theorem clique_state_private_inter (n : ℕ) (S U : Finset (Fin n)) :
    cliqueState n S U∩cliquePrivateSet n =
      (∅ : Finset (Fin n)).disjSum (cliqueTouched n S) := by
  ext z
  cases z <;> simp [cliqueState,cliquePrivateSet]

theorem clique_state_ordinary (n : ℕ) (S U : Finset (Fin n)) :
    gateImbalance (cliquePrivateSet n) (cliqueState n S U)=cliquePrivateImbalance n S.card := by
  simp only [gateImbalance,clique_state_private_inter,card_disjSum,card_empty,zero_add,
    clique_private_card,clique_touched_card,cliquePrivatePresent,cliquePrivateImbalance]
  ring

theorem clique_state_weighted_lower (n : ℕ) (S U : Finset (Fin n)) (su : S⊆U) :
    cliqueIntrinsicLower n S.card≤memberBlockScore (cliquePrivateSet n) (cliqueState n S U) := by
  have low : (S.card:ℤ)≤U.card := by exact_mod_cast card_le_card su
  have high : (U.card:ℤ)≤n := by
    have p : U.card≤n := by simpa using card_le_card (subset_univ U)
    exact_mod_cast p
  let d := cliquePrivateImbalance n S.card
  let p := cliquePrivatePresent n S.card
  let m := cliquePrivateMissing n S.card
  have actual :
      memberBlockScore (cliquePrivateSet n) (cliqueState n S U) = d*(p+(U.card:ℤ))-m := by
    rw [memberBlockScore_formula,clique_state_private_inter]
    simp only [card_disjSum,card_empty,zero_add,clique_private_card,
      cliqueState,Nat.cast_add,clique_touched_card]
    dsimp [d,p,m,cliquePrivateImbalance,cliquePrivatePresent]
    ring
  rw [actual]
  change d*(p+(if d<0 then (n:ℤ) else (S.card:ℤ)))-m≤d*(p+(U.card:ℤ))-m
  split
  · rename_i neg
    have e := mul_le_mul_of_nonpos_left (show p+(U.card:ℤ)≤p+(n:ℤ) by omega) neg.le
    omega
  · rename_i pos
    have e := Int.mul_le_mul_of_nonneg_left (show p+(S.card:ℤ)≤p+(U.card:ℤ) by omega) (le_of_not_gt pos)
    omega

theorem clique_missing_edge_recover (n : ℕ) (S U P Q : Finset (Fin n))
    (s : S.card+2≤n) (p : P.card+2≤n)
    (eq : cliqueState n S U=cliqueState n P Q) : S=P ∧ U=Q := by
  classical
  have gates : U=Q := by
    ext i
    simpa only [clique_state_gate] using Iff.of_eq (congrArg (fun A => Sum.inl i∈A) eq)
  have hit (e : CliqueEdge n) : (e.val∩S).Nonempty↔(e.val∩P).Nonempty := by
    simpa only [clique_state_edge] using Iff.of_eq (congrArg (fun A => Sum.inr e∈A) eq)
  have direction (X Y : Finset (Fin n)) (y : Y.card+2≤n)
      (same : ∀ e : CliqueEdge n,(e.val∩X).Nonempty→(e.val∩Y).Nonempty) : X⊆Y := by
    intro x xX
    by_contra nY
    let C := (univ : Finset (Fin n))\Y
    have cx : x∈C := mem_sdiff.mpr ⟨mem_univ _,nY⟩
    have c2 : 2≤C.card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      omega
    have er : (C.erase x).Nonempty := card_pos.mp (by have := card_erase_add_one cx; omega)
    obtain ⟨z,zC⟩ := er
    obtain ⟨zx,zc⟩ := mem_erase.mp zC
    let e : CliqueEdge n := ⟨{x,z},mem_powersetCard.mpr ⟨subset_univ _,by simp [zx.symm]⟩⟩
    have en : (e.val∩X).Nonempty := ⟨x,mem_inter.mpr ⟨mem_insert_self _ _,xX⟩⟩
    obtain ⟨w,wh⟩ := same e en
    have wY := (mem_inter.mp wh).2
    have wE := (mem_inter.mp wh).1
    change w∈({x,z}:Finset (Fin n)) at wE
    rcases mem_insert.mp wE with rfl|wE
    · exact nY wY
    · exact (mem_sdiff.mp zc).2 ((mem_singleton.mp wE) ▸ wY)
  exact ⟨Subset.antisymm (direction S P p (fun e => (hit e).mp)) (direction P S s (fun e => (hit e).mpr)),gates⟩

#print axioms clique_state_weighted_lower
#print axioms clique_missing_edge_recover
end UnionClosedBoundary
