import OMAStatements.S_mo_231319
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset

namespace OMA.S_mo_231319
open Finset
open scoped BigOperators

private theorem pair_eq {s : Finset (Fin 8)} {x y : Fin 8}
    (h : s.card = 2) (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    s = {x,y} := by
  symm
  apply eq_of_subset_of_card_le
  · simp [insert_subset_iff, hx, hy]
  · simp [h, hne]

private theorem pair_from_point {s : Finset (Fin 8)} {x : Fin 8}
    (h : s.card = 2) (hx : x ∈ s) :
    ∃ y ≠ x, s = {x,y} := by
  have hcard : (s.erase x).card = 1 := by rw [card_erase_of_mem hx,h]
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (s.erase x).card by omega)
  obtain ⟨hne,hys⟩ := mem_erase.mp hy
  exact ⟨y,hne,pair_eq h hx hys (Ne.symm hne)⟩

/-- An intersecting family of four or more pairs has a common point. -/
theorem four_pairs_common (P : Finset (Finset (Fin 8)))
    (hcard : 4 ≤ P.card) (hp : ∀ p ∈ P, p.card = 2)
    (hi : ∀ p ∈ P, ∀ q ∈ P, ¬ Disjoint p q) :
    ∃ x, ∀ p ∈ P, x ∈ p := by
  classical
  obtain ⟨A,hA,B,hB,hne⟩ := one_lt_card.mp (show 1 < P.card by omega)
  obtain ⟨x,hxA,hxB⟩ := Finset.not_disjoint_iff.mp (hi A hA B hB)
  obtain ⟨a,hax,ha⟩ := pair_from_point (hp A hA) hxA
  obtain ⟨b,hbx,hb⟩ := pair_from_point (hp B hB) hxB
  have hab : a ≠ b := fun h => hne (ha.trans ((h ▸ hb : B = {x,a}).symm))
  refine ⟨x,?_⟩
  intro C hC
  by_contra hnx
  have miss (Q : Finset (Fin 8)) (hQ : Q ∈ P) (hx : x ∉ Q) : Q = {a,b} := by
    obtain ⟨u,hu,huA⟩ := Finset.not_disjoint_iff.mp (hi Q hQ A hA)
    obtain ⟨v,hv,hvB⟩ := Finset.not_disjoint_iff.mp (hi Q hQ B hB)
    have hua : u = a := by simpa [ha,show u ≠ x from fun he => hx (he ▸ hu)] using huA
    have hvb : v = b := by simpa [hb,show v ≠ x from fun he => hx (he ▸ hv)] using hvB
    exact pair_eq (hp Q hQ) (hua ▸ hu) (hvb ▸ hv) hab
  have hc := miss C hC hnx
  have hsub : P ⊆ {A,B,C} := by
    intro Q hQ
    by_cases hx : x ∈ Q
    · obtain ⟨u,hu,huC⟩ := Finset.not_disjoint_iff.mp (hi Q hQ C hC)
      simp only [hc,mem_insert,mem_singleton] at huC
      rcases huC with rfl | rfl
      · have he : Q = A := (pair_eq (hp Q hQ) hx hu (Ne.symm hax)).trans ha.symm
        simp [he]
      · have he : Q = B := (pair_eq (hp Q hQ) hx hu (Ne.symm hbx)).trans hb.symm
        simp [he]
    · simp [(miss Q hQ hx).trans hc.symm]
  have hle := card_le_card hsub
  have h3 : ({A,B,C} : Finset (Finset (Fin 8))).card ≤ 3 := by
    have h1 := card_insert_le A ({B,C} : Finset (Finset (Fin 8)))
    have h2 := card_insert_le B ({C} : Finset (Finset (Fin 8)))
    simp only [card_singleton] at h2
    omega
  omega

/-- The pairs in a fixed-triple fiber. -/
def fiber (S : Finset Vertex) (A : Finset (Fin 8)) : Finset (Finset (Fin 8)) :=
  (S.filter (fun v => v.1 = A)).image Prod.snd

theorem mem_fiber {S : Finset Vertex} {A B : Finset (Fin 8)} :
    B ∈ fiber S A ↔ (A,B) ∈ S := by
  simp only [fiber,mem_image,mem_filter,Prod.exists]
  exact ⟨fun ⟨_,_,h,rfl⟩ => h.2 ▸ h.1, fun h => ⟨A,B,⟨h,rfl⟩,rfl⟩⟩

theorem fiber_card_eq (S : Finset Vertex) (A : Finset (Fin 8)) :
    (fiber S A).card = (S.filter (fun v => v.1 = A)).card := by
  apply card_image_of_injOn
  intro a ha b hb h
  exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) h

theorem fiber_four_center {S : Finset Vertex} (hS : independent S)
    {A : Finset (Fin 8)} (h : 4 ≤ (fiber S A).card) :
    ∃ x ∉ A, ∀ p ∈ fiber S A, x ∈ p := by
  obtain ⟨x,hx⟩ := four_pairs_common (fiber S A) h
    (fun p hp => (hS.1 _ (mem_fiber.mp hp)).2.1) (by
      intro p hp q hq hdis
      have hp' := mem_fiber.mp hp
      have hq' := mem_fiber.mp hq
      have hne : (A,p) ≠ (A,q) := by
        intro he
        have he' := congrArg Prod.snd he
        change p = q at he'
        have h0 : p = ∅ := by simpa only [← he',disjoint_self,bot_eq_empty] using hdis
        have h2 := (hS.1 _ hp').2.1
        simp [h0] at h2
      exact hS.2 hp' hq' hne (Or.inl ⟨rfl,hdis⟩))
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (fiber S A).card by omega)
  exact ⟨x,fun ha => disjoint_left.mp (hS.1 _ (mem_fiber.mp hp)).2.2 ha (hx p hp),hx⟩

private theorem fiber_star_contained {S : Finset Vertex} (hS : independent S)
    {A : Finset (Fin 8)} (hA : A.card = 3) {x : Fin 8} (hxA : x ∉ A)
    (hx : ∀ p ∈ fiber S A, x ∈ p) :
    ∃ W : Finset (Fin 8), W.card = 4 ∧
      (∀ y, y ∈ W ↔ y ≠ x ∧ y ∉ A) ∧
      fiber S A ⊆ W.image (fun y => {x,y}) := by
  let W := (univ \ A).erase x
  have hWx : x ∈ (univ \ A) := by simp [hxA]
  have hW : W.card = 4 := by
    rw [card_erase_of_mem hWx,card_sdiff_of_subset (subset_univ A),card_univ,Fintype.card_fin,hA]
  have hsub : fiber S A ⊆ W.image (fun y => {x,y}) := by
    intro p hp
    obtain ⟨_,h2,hdis⟩ := hS.1 _ (mem_fiber.mp hp)
    obtain ⟨y,hy,he⟩ := pair_from_point h2 (hx p hp)
    change p = {x,y} at he
    have hyP : y ∈ p := by rw [he]; exact mem_insert_of_mem (mem_singleton_self _)
    have hyA : y ∉ A := fun h => disjoint_left.mp hdis h hyP
    exact mem_image.mpr ⟨y,by simp [W,hy,hyA],he.symm⟩
  exact ⟨W,hW,fun y => by simp [W],hsub⟩

/-- Every fixed-triple fiber has at most four pairs. -/
theorem fiber_card_le_four {S : Finset Vertex} (hS : independent S)
    {A : Finset (Fin 8)} (hA : A.card = 3) : (fiber S A).card ≤ 4 := by
  by_contra! hlarge
  obtain ⟨x,hxA,hx⟩ := fiber_four_center hS (by omega : 4 ≤ (fiber S A).card)
  obtain ⟨W,hW,_,hsub⟩ := fiber_star_contained hS hA hxA hx
  have hle := (card_le_card hsub).trans card_image_le
  omega

/-- Equality in a fiber forces an entire star, not just a common point. -/
theorem fiber_four_star {S : Finset Vertex} (hS : independent S)
    {A : Finset (Fin 8)} (hA : A.card = 3) (hf : (fiber S A).card = 4) :
    ∃ x ∉ A, ∀ p, p ∈ fiber S A ↔ p.card = 2 ∧ Disjoint A p ∧ x ∈ p := by
  obtain ⟨x,hxA,hx⟩ := fiber_four_center hS (by omega : 4 ≤ (fiber S A).card)
  obtain ⟨W,hW,hw,hsub⟩ := fiber_star_contained hS hA hxA hx
  have himg : (W.image (fun y => ({x,y} : Finset (Fin 8)))).card ≤ 4 := card_image_le.trans hW.le
  have heq : fiber S A = W.image (fun y => {x,y}) :=
    eq_of_subset_of_card_le hsub (himg.trans hf.ge)
  refine ⟨x,hxA,fun p => ⟨?_,?_⟩⟩
  · intro hp
    have h := (hS.1 _ (mem_fiber.mp hp)).2
    exact ⟨h.1,h.2,hx p hp⟩
  · rintro ⟨h2,hd,hxp⟩
    obtain ⟨y,hy,he⟩ := pair_from_point h2 hxp
    have hyP : y ∈ p := by simp [he]
    have hyA : y ∉ A := fun h => disjoint_left.mp hd h hyP
    rw [heq]
    exact mem_image.mpr ⟨y,(hw y).2 ⟨hy,hyA⟩,he.symm⟩

/-- Elementary upper bound from the 56 fixed-triple fibers. -/
theorem upper224 {S : Finset Vertex} (hS : independent S) : S.card ≤ 224 := by
  classical
  let T := (univ : Finset (Fin 8)).powersetCard 3
  have hT : T.card = 56 := by
    rw [card_powersetCard,card_univ,Fintype.card_fin]
    decide
  have mapT : ∀ v ∈ S, v.1 ∈ T := by
    intro v hv
    exact mem_powersetCard.mpr ⟨subset_univ _,(hS.1 _ hv).1⟩
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) mapT]
  calc
    _ ≤ ∑ _a ∈ T, 4 := by
      apply sum_le_sum
      intro a ha
      rw [← fiber_card_eq]
      exact fiber_card_le_four hS (mem_powersetCard.mp ha).2
    _ = _ := by simp [hT]

#print axioms upper224
end OMA.S_mo_231319


namespace OMA.S_mo_231319
open Finset
open scoped BigOperators

def triples : Finset (Finset (Fin 8)) := (univ : Finset (Fin 8)).powersetCard 3

theorem mem_triples {A : Finset (Fin 8)} : A ∈ triples ↔ A.card = 3 := by
  simp [triples,mem_powersetCard]

theorem card_triples : triples.card = 56 := by
  simp [triples,card_powersetCard]
  decide

theorem sum_fiber_cards {S : Finset Vertex} (hS : independent S) :
    ∑ A ∈ triples, (fiber S A).card = S.card := by
  simp only [fiber_card_eq]
  exact (card_eq_sum_card_fiberwise (f := Prod.fst)
    (fun v hv => mem_triples.mpr (hS.1 v hv).1)).symm

theorem total_deficit {S : Finset Vertex} (hS : independent S) :
    (∑ A ∈ triples, (4 - (fiber S A).card)) + S.card = 224 := by
  rw [← sum_fiber_cards hS, ← sum_add_distrib]
  calc
    _ = ∑ _A ∈ triples, 4 := by
      apply sum_congr rfl
      exact fun A hA => Nat.sub_add_cancel (fiber_card_le_four hS (mem_triples.mp hA))
    _ = _ := by simp [card_triples]

/-- A family of at least 223 vertices has only full stars, or one fiber
with three pairs and full stars everywhere else. -/
theorem near_max_profile {S : Finset Vertex} (hS : independent S) (hlarge : 223 ≤ S.card) :
    (∀ A ∈ triples, (fiber S A).card = 4) ∨
    ∃ B ∈ triples, (fiber S B).card = 3 ∧
      ∀ A ∈ triples, A ≠ B → (fiber S A).card = 4 := by
  classical
  let d := fun A => 4 - (fiber S A).card
  have ht := total_deficit hS
  change (∑ A ∈ triples, d A) + S.card = 224 at ht
  by_cases hfull : ∀ A ∈ triples, (fiber S A).card = 4
  · exact Or.inl hfull
  · push Not at hfull
    obtain ⟨B,hB,hB4⟩ := hfull
    have hb := fiber_card_le_four hS (mem_triples.mp hB)
    have hBpos : 1 ≤ d B := by
      dsimp [d]
      omega
    have hBsum : d B ≤ ∑ A ∈ triples, d A := single_le_sum (fun _ _ => Nat.zero_le _) hB
    have hB3 : (fiber S B).card = 3 := by
      change 4 - (fiber S B).card ≤ ∑ A ∈ triples, d A at hBsum
      omega
    refine Or.inr ⟨B,hB,hB3,?_⟩
    intro A hA hne
    have hA_le : d A ≤ ∑ C ∈ triples.erase B, d C :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hne,hA⟩)
    have he := sum_erase_add triples d hB
    have ha := fiber_card_le_four hS (mem_triples.mp hA)
    change 4 - (fiber S A).card ≤ ∑ C ∈ triples.erase B, d C at hA_le
    omega

/-- The second type of adjacency forbids two disjoint full-star triples
from both choosing their centers in the leftover pair. -/
theorem disjoint_stars_forbid {S : Finset Vertex} (hS : independent S)
    {A B : Finset (Fin 8)} (hA : A ∈ triples) (hB : B ∈ triples) (hd : Disjoint A B)
    {x y : Fin 8}
    (hstarA : ∀ p, p.card = 2 ∧ Disjoint A p ∧ x ∈ p → p ∈ fiber S A)
    (hstarB : ∀ p, p.card = 2 ∧ Disjoint B p ∧ y ∈ p → p ∈ fiber S B)
    (hx : x ∉ A) (hy : y ∉ B) : x ∈ B ∨ y ∈ A := by
  classical
  by_contra hn
  have hxB : x ∉ B := fun h => hn (Or.inl h)
  have hyA : y ∉ A := fun h => hn (Or.inr h)
  let p := (univ : Finset (Fin 8)) \ (A ∪ B)
  have hc : p.card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ,Fintype.card_fin,card_union_of_disjoint hd,
      mem_triples.mp hA,mem_triples.mp hB]
  have hap : Disjoint A p := by
    apply disjoint_left.mpr
    intro j hj h
    exact (mem_sdiff.mp h).2 (mem_union_left _ hj)
  have hbp : Disjoint B p := by
    apply disjoint_left.mpr
    intro j hj h
    exact (mem_sdiff.mp h).2 (mem_union_right _ hj)
  have rx : x ∈ p := by simp [p,hx,hxB]
  have ry : y ∈ p := by simp [p,hy,hyA]
  have ha' := mem_fiber.mp (hstarA p ⟨hc,hap,rx⟩)
  have hb' := mem_fiber.mp (hstarB p ⟨hc,hbp,ry⟩)
  have hab : (A,p) ≠ (B,p) := by
    intro he
    have eh : A = B := congrArg Prod.fst he
    have h0 : A = ∅ := by simpa only [← eh,disjoint_self,bot_eq_empty] using hd
    have h3 := mem_triples.mp hA
    simp [h0] at h3
  exact hS.2 ha' hb' hab (Or.inr ⟨rfl,hd⟩)

#print axioms near_max_profile
#print axioms disjoint_stars_forbid
end OMA.S_mo_231319
