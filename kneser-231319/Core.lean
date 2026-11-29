import Statement
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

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

end OMA.S_mo_231319

namespace OMA.S_mo_231319
open Finset
open scoped BigOperators

theorem independent_mono {S T : Finset Vertex} (hS : independent S) (hT : T ⊆ S) :
    independent T := by
  refine ⟨fun v hv => hS.1 v (hT hv),?_⟩
  intro a ha b hb
  exact hS.2 (hT ha) (hT hb)

/-- It suffices to eliminate exact size 223. The restriction to that size
eliminates the case where every fiber has cardinality four. -/
theorem one_exception_of_large {S : Finset Vertex} (hS : independent S) (hlarge : 223 ≤ S.card) :
    ∃ T ⊆ S, independent T ∧ T.card = 223 ∧
      ∃ B ∈ triples, (fiber T B).card = 3 ∧
        ∀ A ∈ triples, A ≠ B → (fiber T A).card = 4 := by
  obtain ⟨T,hTS,hT⟩ := exists_subset_card_eq hlarge
  have hi := independent_mono hS hTS
  refine ⟨T,hTS,hi,hT,?_⟩
  rcases near_max_profile hi hT.ge with hall | h
  · have hsum := sum_fiber_cards hi
    have he : (∑ A ∈ triples, (fiber T A).card) = 224 := by
      calc
        _ = ∑ _A ∈ triples, 4 := sum_congr rfl hall
        _ = _ := by simp [card_triples]
    omega
  · exact h

/-- The exceptional pair forbids both its elements as centers of the full
star associated with its complementary triple. -/
theorem exceptional_pair_forbid {S : Finset Vertex} (hS : independent S)
    {A B p : Finset (Fin 8)} (hA : A ∈ triples) (hAB : Disjoint A B)
    (hAp : Disjoint A p) (hp : p ∈ fiber S B)
    {x : Fin 8} (hstar : ∀ q, q.card = 2 ∧ Disjoint A q ∧ x ∈ q → q ∈ fiber S A) :
    x ∉ p := by
  intro hx
  have hb := mem_fiber.mp hp
  have ha := mem_fiber.mp (hstar p ⟨(hS.1 _ hb).2.1,hAp,hx⟩)
  have hne : (A,p) ≠ (B,p) := by
    intro he
    have h : A = B := congrArg Prod.fst he
    have h0 : A = ∅ := by simpa only [← h,disjoint_self,bot_eq_empty] using hAB
    have h3 := mem_triples.mp hA
    simp [h0] at h3
  exact hS.2 ha hb hne (Or.inr ⟨rfl,hAB⟩)

end OMA.S_mo_231319

namespace OMA.S_mo_231319
open Finset

private theorem two_card_eq {s : Finset (Fin 8)} {a b : Fin 8}
    (h : s.card = 2) (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) : s = {a,b} := by
  symm
  apply eq_of_subset_of_card_le
  · simp [insert_subset_iff, ha, hb]
  · simp [h,hne]

private theorem two_card_at {s : Finset (Fin 8)} {a : Fin 8}
    (h : s.card = 2) (ha : a ∈ s) : ∃ b ≠ a, s = {a,b} := by
  have hc : (s.erase a).card = 1 := by rw [card_erase_of_mem ha,h]
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (s.erase a).card by omega)
  obtain ⟨hne,hbs⟩ := mem_erase.mp hb
  exact ⟨b,hne,two_card_eq h ha hbs hne.symm⟩

/-- Three distinct, pairwise intersecting pairs form precisely a triangle
or a three-edge star. The parameters are explicitly distinct. -/
theorem three_pairs_shape (P : Finset (Finset (Fin 8))) (hc : P.card = 3)
    (hp : ∀ p ∈ P, p.card = 2)
    (hi : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ¬ Disjoint p q) :
    (∃ x a b : Fin 8, a ≠ x ∧ b ≠ x ∧ a ≠ b ∧
      P = {{x,a},{x,b},{a,b}}) ∨
    (∃ x a b c : Fin 8, a ≠ x ∧ b ≠ x ∧ c ≠ x ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ P = {{x,a},{x,b},{x,c}}) := by
  classical
  obtain ⟨A,hA,B,hB,hab⟩ := one_lt_card.mp (show 1 < P.card by omega)
  have hBA : B ∈ P.erase A := mem_erase.mpr ⟨hab.symm,hB⟩
  have hrem : ((P.erase A).erase B).card = 1 := by rw [card_erase_of_mem hBA,card_erase_of_mem hA,hc]
  obtain ⟨C,hC'⟩ := card_pos.mp (show 0 < ((P.erase A).erase B).card by omega)
  obtain ⟨hCB,hC''⟩ := mem_erase.mp hC'
  obtain ⟨hCA,hC⟩ := mem_erase.mp hC''
  have hP : P = {A,B,C} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,hA,hB,hC]
    · rw [hc,card_insert_of_notMem (by simp [hab,hCA.symm]),
        card_insert_of_notMem (by simp [hCB.symm]),card_singleton]
  obtain ⟨x,hxA,hxB⟩ := Finset.not_disjoint_iff.mp (hi A hA B hB hab)
  obtain ⟨a,hax,ha⟩ := two_card_at (hp A hA) hxA
  obtain ⟨b,hbx,hb⟩ := two_card_at (hp B hB) hxB
  have hnab : a ≠ b := by
    intro h
    subst b
    exact hab (ha.trans hb.symm)
  by_cases hxC : x ∈ C
  · obtain ⟨c,hcx,hCeq⟩ := two_card_at (hp C hC) hxC
    have hnac : a ≠ c := by
      intro h
      subst c
      exact hCA (hCeq.trans ha.symm)
    have hnbc : b ≠ c := by
      intro h
      subst c
      exact hCB (hCeq.trans hb.symm)
    exact Or.inr ⟨x,a,b,c,hax,hbx,hcx,hnab,hnac,hnbc,by rw [hP,ha,hb,hCeq]⟩
  · obtain ⟨u,hu,huA⟩ := Finset.not_disjoint_iff.mp (hi C hC A hA hCA)
    obtain ⟨v,hv,hvB⟩ := Finset.not_disjoint_iff.mp (hi C hC B hB hCB)
    have hua : u = a := by simpa [ha,show u ≠ x from fun h => hxC (h ▸ hu)] using huA
    have hvb : v = b := by simpa [hb,show v ≠ x from fun h => hxC (h ▸ hv)] using hvB
    have hCeq := two_card_eq (hp C hC) (hua ▸ hu) (hvb ▸ hv) hnab
    exact Or.inl ⟨x,a,b,hax,hbx,hnab,by rw [hP,ha,hb,hCeq]⟩

theorem fiber_three_shape {S : Finset Vertex} (hS : independent S)
    {A : Finset (Fin 8)} (hf : (fiber S A).card = 3) :
    (∃ x a b : Fin 8, a ≠ x ∧ b ≠ x ∧ a ≠ b ∧
      fiber S A = {{x,a},{x,b},{a,b}}) ∨
    (∃ x a b c : Fin 8, a ≠ x ∧ b ≠ x ∧ c ≠ x ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ fiber S A = {{x,a},{x,b},{x,c}}) := by
  refine three_pairs_shape _ hf (fun p hp => (hS.1 _ (mem_fiber.mp hp)).2.1) ?_
  intro p hp q hq ne hd
  have hv : (A,p) ≠ (A,q) := fun h => ne (congrArg Prod.snd h)
  exact hS.2 (mem_fiber.mp hp) (mem_fiber.mp hq) hv (Or.inl ⟨rfl,hd⟩)

end OMA.S_mo_231319


namespace OMA.S_mo_231319
open Finset

def relabelVertex (e : Equiv.Perm (Fin 8)) : Vertex ↪ Vertex :=
  (mapEmbedding e.toEmbedding).toEmbedding.prodMap (mapEmbedding e.toEmbedding).toEmbedding

def relabel (e : Equiv.Perm (Fin 8)) (S : Finset Vertex) : Finset Vertex :=
  S.map (relabelVertex e)

theorem relabel_card (e : Equiv.Perm (Fin 8)) (S : Finset Vertex) :
    (relabel e S).card = S.card := card_map _

theorem valid_relabel_iff (e : Equiv.Perm (Fin 8)) (v : Vertex) :
    valid (relabelVertex e v) ↔ valid v := by
  change (_ = _ ∧ _ = _ ∧ Disjoint (v.1.map e.toEmbedding) (v.2.map e.toEmbedding)) ↔ _
  simp [valid,relabelVertex,disjoint_map]

theorem adjacent_relabel_iff (e : Equiv.Perm (Fin 8)) (v w : Vertex) :
    adjacent (relabelVertex e v) (relabelVertex e w) ↔ adjacent v w := by
  change
    (v.1.map e.toEmbedding = w.1.map e.toEmbedding ∧ Disjoint (v.2.map e.toEmbedding) (w.2.map e.toEmbedding)) ∨
    (v.2.map e.toEmbedding = w.2.map e.toEmbedding ∧ Disjoint (v.1.map e.toEmbedding) (w.1.map e.toEmbedding)) ↔ _
  simp [adjacent,disjoint_map]

theorem independent_relabel (e : Equiv.Perm (Fin 8)) {S : Finset Vertex} (hS : independent S) :
    independent (relabel e S) := by
  refine ⟨?_,?_⟩
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hv
    exact (valid_relabel_iff e a).2 (hS.1 a ha)
  · intro v hv w hw hne
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hv
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hw
    exact fun adj => hS.2 ha hb (fun eq => hne (congrArg (relabelVertex e) eq))
      ((adjacent_relabel_iff e a b).1 adj)

theorem fiber_relabel (e : Equiv.Perm (Fin 8)) (S : Finset Vertex) (A : Finset (Fin 8)) :
    fiber (relabel e S) (A.map e.toEmbedding) =
      (fiber S A).map (mapEmbedding e.toEmbedding).toEmbedding := by
  ext p
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,he⟩ := mem_map.mp (mem_fiber.mp h)
    change (a.map e.toEmbedding,b.map e.toEmbedding) = (A.map e.toEmbedding,p) at he
    have hA : a = A := map_inj.mp (congrArg Prod.fst he)
    subst a
    exact mem_map.mpr ⟨b,mem_fiber.mpr hab,congrArg Prod.snd he⟩
  · intro h
    obtain ⟨b,hb,he⟩ := mem_map.mp h
    apply mem_fiber.mpr
    exact mem_map.mpr ⟨(A,b),mem_fiber.mp hb,Prod.ext rfl he⟩

end OMA.S_mo_231319

namespace OMA.S_mo_231319

private def perms : List (Equiv.Perm (Fin 8)) :=
  [Equiv.refl _, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
    (Equiv.swap 0 1).trans (Equiv.swap 0 2),
    (Equiv.swap 0 2).trans (Equiv.swap 0 1)]

def centerCases : List (Fin 8 × Fin 8 × Fin 8) :=
  [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2)]

private def lift3 (a : Fin 3) : Fin 8 := ⟨a.val,by omega⟩

private theorem finite_cases : ∀ a b c : Fin 3,
    perms.any (fun e => centerCases.contains (e (lift3 a),e (lift3 b),e (lift3 c))) = true := by
  decide +kernel

private theorem fixes_outside (e : Equiv.Perm (Fin 8)) (he : e ∈ perms)
    (x : Fin 8) (hx : 3 ≤ x.val) : e x = x := by
  have h0 : x ≠ 0 := fun h => by subst x; exact (by decide : ¬ 3 ≤ (0 : Fin 8).val) hx
  have h1 : x ≠ 1 := fun h => by subst x; exact (by decide : ¬ 3 ≤ (1 : Fin 8).val) hx
  have h2 : x ≠ 2 := fun h => by subst x; exact (by decide : ¬ 3 ≤ (2 : Fin 8).val) hx
  simp only [perms,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with h | h | h | h | h | h <;>
    simp [h,Equiv.swap_apply_def,h0,h1,h2]

/-- Up to a permutation supported on the exceptional triple, the centers
on the three complementary full triples have only five equality patterns. -/
theorem normalize_center_choices (a b c : Fin 8)
    (ha : a.val < 3) (hb : b.val < 3) (hc : c.val < 3) :
    ∃ e : Equiv.Perm (Fin 8),
      (∀ x : Fin 8, 3 ≤ x.val → e x = x) ∧ (e a,e b,e c) ∈ centerCases := by
  obtain ⟨e,he,hcases⟩ := List.any_eq_true.mp (finite_cases ⟨a.val,ha⟩ ⟨b.val,hb⟩ ⟨c.val,hc⟩)
  exact ⟨e,fixes_outside e he,List.contains_iff_mem.mp hcases⟩

end OMA.S_mo_231319

namespace Kneser231319Search

abbrev Domains := List (Nat × Nat)

def bits (mask : Nat) : List Nat := (List.range 8).filter (fun i => mask.testBit i)
def keys : List Nat := (List.range 256).filter (fun a => (bits a).length == 3 && a != 7)

def initial (exceptionalPairs : List Nat) : Domains := keys.map fun a =>
  (a, (exceptionalPairs.filter (fun p => a == 248 ^^^ p)).foldl
    (fun d p => d &&& (255 ^^^ p)) (255 ^^^ a))

def Holds (f : Nat → Nat) (ds : Domains) : Prop :=
  ∀ a d, (a,d) ∈ ds → d.testBit (f a) = true

def Bounded (f : Nat → Nat) : Prop := ∀ a, f a < 8

def Compatible (f : Nat → Nat) : Prop :=
  ∀ a ∈ keys, ∀ b ∈ keys, a &&& b = 0 →
      b.testBit (f a) = true ∨ a.testBit (f b) = true

def ValidKeys (ds : Domains) : Prop := ∀ a d, (a,d) ∈ ds → a ∈ keys

def shrink (a d : Nat) (ds : Domains) : Domains :=
  ds.map fun (b,e) =>
    if a &&& b == 0 && d &&& b == 0 then (b,e &&& a) else (b,e)

theorem shrink_preserves {f : Nat → Nat} {ds : Domains} {a d : Nat}
    (hf : Holds f ds) (hv : ValidKeys ds) (ha : a ∈ keys)
    (hd : d.testBit (f a) = true) (hc : Compatible f) :
    Holds f (shrink a d ds) ∧ ValidKeys (shrink a d ds) := by
  have step (b e : Nat) (h : (b,e) ∈ ds) (hab : a &&& b = 0)
      (hdb : d &&& b = 0) : (e &&& a).testBit (f b) = true := by
    have hb := hc a ha b (hv b e h) hab
    have hn : b.testBit (f a) ≠ true := by
      intro h'
      have hz := congrArg (fun n : Nat => n.testBit (f a)) hdb
      simp [Nat.testBit_and,hd,h'] at hz
    simp [Nat.testBit_and,hf b e h,hb.resolve_left hn]
  constructor <;> intro b e h
  all_goals
    obtain ⟨⟨c,g⟩,hm,he⟩ := List.mem_map.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    split at he
    · next hs =>
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      subst b
      subst e
      first | exact step c g hm hs.1 hs.2 | exact hv c g hm
    · obtain ⟨h1,h2⟩ := Prod.mk.inj he
      subst b
      subst e
      first | exact hf c g hm | exact hv c g hm

def empty (ds : Domains) : Bool := ds.any (fun p => p.2 == 0)

def goodSize (entry : Nat × Nat) : Nat :=
  let c := (bits entry.2).length
  if 1 < c then c else 9

def pick (ds : Domains) : Nat × Nat :=
  ds.foldl (fun best p => if goodSize p < goodSize best then p else best) (0,0)

def assign (a i : Nat) (ds : Domains) : Domains :=
  ds.map fun (b,e) => if b == a then (b,2^i) else (b,e)

/-- Scan one snapshot. Shrinking with its (possibly stale) domains still preserves solutions. -/
def sweep (todo ds : Domains) : Domains :=
  todo.foldl (fun cur (a,d) => shrink a d cur) ds

def stabilize : Nat → Domains → Domains
  | 0, ds => ds
  | n+1, ds =>
    let next := sweep ds ds
    if empty next || next == ds then next else stabilize n next

private theorem sweep_preserves {f : Nat → Nat} (todo ds : Domains)
    (ht : Holds f todo) (hvt : ValidKeys todo)
    (hd : Holds f ds) (hvd : ValidKeys ds) (hc : Compatible f) :
    Holds f (sweep todo ds) ∧ ValidKeys (sweep todo ds) := by
  induction todo generalizing ds with
  | nil => exact ⟨hd,hvd⟩
  | cons a todo ih =>
    have hs := shrink_preserves hd hvd (hvt a.1 a.2 (by simp))
        (ht a.1 a.2 (by simp)) hc
    exact ih _ (fun x y h => ht x y (List.mem_cons_of_mem _ h))
      (fun x y h => hvt x y (List.mem_cons_of_mem _ h)) hs.1 hs.2

private theorem stabilize_preserves {f : Nat → Nat} (fuel : Nat) (ds : Domains)
    (hd : Holds f ds) (hv : ValidKeys ds) (hc : Compatible f) :
    Holds f (stabilize fuel ds) ∧ ValidKeys (stabilize fuel ds) := by
  induction fuel generalizing ds with
  | zero => exact ⟨hd,hv⟩
  | succ n ih =>
    have hnext := sweep_preserves ds ds hd hv hd hv hc
    simp only [stabilize]
    split
    · exact hnext
    · exact ih _ hnext.1 hnext.2

private theorem assign_preserves_search {f : Nat → Nat} {ds : Domains} (a : Nat)
    (hd : Holds f ds) (hv : ValidKeys ds) :
    Holds f (assign a (f a) ds) ∧ ValidKeys (assign a (f a) ds) := by
  constructor <;> intro b e h
  all_goals
    obtain ⟨⟨c,g⟩,hm,he⟩ := List.mem_map.mp h
    simp only [beq_iff_eq] at he
    split at he
    · next hs =>
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      subst b
      subst e
      subst a
      first | (solve | simp) | exact hv _ _ hm
    · obtain ⟨h1,h2⟩ := Prod.mk.inj he
      subst b
      subst e
      first | exact hd _ _ hm | exact hv _ _ hm

def search : Nat → Domains → Bool
  | 0, _ => true
  | n+1, ds =>
    let next := stabilize 10 ds
    if empty next then false else
      let p := pick next
      if 1 < (bits p.2).length then
        if next.contains p then
          (bits p.2).any (fun i => search n (assign p.1 i next))
        else true
      else true

theorem search_sound {f : Nat → Nat} (fuel : Nat) (ds : Domains)
    (hd : Holds f ds) (hv : ValidKeys ds) (hc : Compatible f) (hb : Bounded f) :
    search fuel ds = true := by
  induction fuel generalizing ds with
  | zero => rfl
  | succ n ih =>
    have hn := stabilize_preserves 10 ds hd hv hc
    simp only [search]
    split
    · next h =>
      obtain ⟨⟨a,d⟩,hm,hz⟩ := List.any_eq_true.mp h
      simp only [beq_iff_eq] at hz
      have hx := hn.1 a d hm
      simp [hz] at hx
    · split
      · split
        · next hm =>
          let p := pick (stabilize 10 ds)
          have hp : p ∈ stabilize 10 ds := List.contains_iff_mem.mp hm
          apply List.any_eq_true.mpr
          refine ⟨f p.1, ?_, ?_⟩
          · change f p.1 ∈ bits p.2
            simp [bits, hb p.1, hn.1 p.1 p.2 hp]
          · have ha := assign_preserves_search p.1 hn.1 hn.2
            exact ih _ ha.1 ha.2
        · rfl
      · rfl

end Kneser231319Search

namespace Kneser231319Search

theorem assign_preserves {f : Nat → Nat} {ds : Domains} (a : Nat)
    (hd : Holds f ds) (hv : ValidKeys ds) :
    Holds f (assign a (f a) ds) ∧ ValidKeys (assign a (f a) ds) := by
  constructor <;> intro b e h
  all_goals
    obtain ⟨⟨c,g⟩,hm,he⟩ := List.mem_map.mp h
    simp only [beq_iff_eq] at he
    split at he
    · next hs =>
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      subst b
      subst e
      subst a
      first | (solve | simp) | exact hv _ _ hm
    · obtain ⟨h1,h2⟩ := Prod.mk.inj he
      subst b
      subst e
      first | exact hd _ _ hm | exact hv _ _ hm

theorem initial_valid (ps : List Nat) : ValidKeys (initial ps) := by
  intro a d h
  obtain ⟨i,hi,he⟩ := List.mem_map.mp h
  have e : i = a := congrArg Prod.fst he
  exact e ▸ hi

/-- Three externally chosen centers restrict the domain without losing the
assignment being tested. -/
theorem sound_after_three_assigns {f : Nat → Nat} {ds : Domains}
    (h : Holds f ds) (hv : ValidKeys ds) (hc : Compatible f) (hb : Bounded f)
    {a b c x y z : Nat} (ha : f a = x) (hbb : f b = y) (hcc : f c = z)
    (fuel : Nat) :
    search fuel (assign c z (assign b y (assign a x ds))) = true := by
  rw [← ha,← hbb,← hcc]
  have h1 := assign_preserves a h hv
  have h2 := assign_preserves b h1.1 h1.2
  have h3 := assign_preserves c h2.1 h2.2
  exact search_sound _ _ h3.1 h3.2 hc hb

def trianglePairs : List Nat := [24,40,48]
def starPairs : List Nat := [24,40,72]

theorem triangle_forced_slots : (224,7) ∈ initial trianglePairs ∧
    (208,7) ∈ initial trianglePairs ∧ (200,7) ∈ initial trianglePairs := by
  decide +kernel

theorem star_forced_slots : (224,7) ∈ initial starPairs ∧
    (208,7) ∈ initial starPairs ∧ (176,7) ∈ initial starPairs := by
  decide +kernel

private theorem seven_testBit {n : Nat} (hn : n < 8) (h : Nat.testBit 7 n = true) :
    n < 3 := by
  have htest : ∀ x : Fin 8, Nat.testBit 7 x.val = true → x.val < 3 := by decide +kernel
  exact htest ⟨n,hn⟩ h

theorem triangle_centers_small {f : Nat → Nat} (h : Holds f (initial trianglePairs)) (hb : Bounded f) :
    f 224 < 3 ∧ f 208 < 3 ∧ f 200 < 3 := by
  obtain ⟨h1,h2,h3⟩ := triangle_forced_slots
  exact ⟨seven_testBit (hb _) (h _ _ h1),seven_testBit (hb _) (h _ _ h2),
    seven_testBit (hb _) (h _ _ h3)⟩

theorem star_centers_small {f : Nat → Nat} (h : Holds f (initial starPairs)) (hb : Bounded f) :
    f 224 < 3 ∧ f 208 < 3 ∧ f 176 < 3 := by
  obtain ⟨h1,h2,h3⟩ := star_forced_slots
  exact ⟨seven_testBit (hb _) (h _ _ h1),seven_testBit (hb _) (h _ _ h2),
    seven_testBit (hb _) (h _ _ h3)⟩

end Kneser231319Search

namespace Kneser231319Search.Packed
open Kneser231319Search

abbrev Board := Nat
abbrev Stack := List Board

def atSlot (s : Board) (a : Nat) : Nat := (s >>> (8 * a)) % 2^8

def clear (s : Board) (a mask : Nat) : Board :=
  s ^^^ (((atSlot s a) &&& mask) <<< (8 * a))

def Key (a : Nat) : Bool := decide (a < 256) && ((bits a).length == 3) && (a != 7)

theorem key_mem (a : Nat) : Key a = true ↔ a ∈ keys := by
  simp [Key, keys, and_assoc]

def Fits (f : Nat → Nat) (s : Board) : Prop :=
  ∀ a ∈ keys, (atSlot s a).testBit (f a) = true

inductive Step where
  | narrow (source target : Nat)
  | branch (a i : Nat)
  | close (a : Nat)

def replayStep : Step → Stack → Option Stack
  | .narrow a b, s :: rest =>
    if Key a && Key b && (a &&& b == 0) && (atSlot s a &&& b == 0) then
      some (clear s b (255 ^^^ a) :: rest)
    else none
  | .branch a i, s :: rest =>
    if Key a then
      some (clear s a (255 ^^^ (2 ^ i)) :: clear s a (2 ^ i) :: rest)
    else none
  | .close a, s :: rest =>
    if Key a && (atSlot s a == 0) then some rest else none
  | _, [] => none

private theorem bit255 (i : Nat) (h : i < 8) : Nat.testBit 255 i = true := by
  have hc : ∀ j : Fin 8, Nat.testBit 255 j.val = true := by decide +kernel
  exact hc ⟨i,h⟩

private theorem fits_clear {s : Board} {f : Nat → Nat} {a mask : Nat}
    (hs : Fits f s) (hb : Bounded f) (hm : mask.testBit (f a) = false) :
    Fits f (clear s a mask) := by
  intro b hk
  have H := hs b hk
  have hfb := hb b
  have hslot : s.testBit (8 * b + f b) = true := by simpa only [atSlot,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,hfb,decide_true,Bool.true_and] using H
  unfold atSlot clear
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_xor]
  suffices hz : (((atSlot s a) &&& mask) <<< (8*a)).testBit (8*b + f b) = false by
    simp [hz,hslot,hfb]
  by_cases he : a = b
  · subst b
    have q : 8 * a + f a - 8 * a = f a := by omega
    simp [Nat.testBit_shiftLeft,q,Nat.testBit_and,hm]
  · by_cases hlt : b < a
    · have hnot : ¬ (8 * b + f b ≥ 8 * a) := by omega
      simp [Nat.testBit_shiftLeft,hnot]
    · have hnot : ¬ (8 * b + f b - 8 * a < 8) := by omega
      simp only [Nat.testBit_shiftLeft,Nat.testBit_and,atSlot,Nat.testBit_mod_two_pow,hnot,decide_false,Bool.false_and,Bool.and_false]

/-- A replay operation either refines a possible assignment, partitions it
between both child states, or removes an impossible state. -/
theorem replayStep_sound {f : Nat → Nat} (hCompat : Compatible f) (hBound : Bounded f)
    {op : Step} {stack next : Stack}
    (h : replayStep op stack = some next)
    (hf : ∃ s ∈ stack, Fits f s) : ∃ s ∈ next, Fits f s := by
  cases stack with
  | nil => simp at hf
  | cons s rest =>
    obtain ⟨z,hz,hfit⟩ := hf
    cases op with
    | narrow a b =>
      simp only [replayStep] at h
      split at h
      · next hguard =>
        simp only [Bool.and_eq_true,beq_iff_eq] at hguard
        rcases hguard with ⟨⟨⟨ka,kb⟩,hab⟩,hdb⟩
        cases h
        rcases List.mem_cons.mp hz with he | he
        · subst z
          have hlabel := hCompat a ((key_mem _).mp ka) b ((key_mem _).mp kb) hab
          have hn : b.testBit (f a) ≠ true := by
            intro hh
            have hd := congrArg (fun n : Nat => n.testBit (f a)) hdb
            simp [Nat.testBit_and,hfit a ((key_mem _).mp ka),hh] at hd
          have hnew : (255 ^^^ a).testBit (f b) = false := by
            simp [Nat.testBit_xor,bit255 _ (hBound b),hlabel.resolve_left hn]
          exact ⟨_,by simp,fits_clear hfit hBound hnew⟩
        · exact ⟨z,List.mem_cons_of_mem _ he,hfit⟩
      · cases h
    | branch a i =>
      simp only [replayStep] at h
      split at h
      · cases h
        rcases List.mem_cons.mp hz with he | he
        · subst z
          by_cases hh : (2 ^ i : Nat).testBit (f a) = true
          · have hm : (255 ^^^ (2 ^ i)).testBit (f a) = false := by
              simp [Nat.testBit_xor,bit255 _ (hBound a),hh]
            exact ⟨_,by simp,fits_clear hfit hBound hm⟩
          · have hm : (2 ^ i : Nat).testBit (f a) = false := Bool.eq_false_iff.mpr hh
            exact ⟨_,by simp,fits_clear hfit hBound hm⟩
        · exact ⟨z,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he),hfit⟩
      · cases h
    | close a =>
      simp only [replayStep] at h
      split at h
      · next hguard =>
        simp only [Bool.and_eq_true,beq_iff_eq] at hguard
        obtain ⟨ka,ha⟩ := hguard
        cases h
        rcases List.mem_cons.mp hz with he | he
        · subst z
          have hbit := hfit a ((key_mem _).mp ka)
          simp [ha] at hbit
        · exact ⟨z,he,hfit⟩
      · cases h

def replay (steps : List Step) (stack : Stack) : Option Stack :=
  steps.foldlM (fun st op => replayStep op st) stack

theorem replay_sound {f : Nat → Nat} (hc : Compatible f) (hb : Bounded f)
    (steps : List Step) {st out : Stack}
    (hcheck : replay steps st = some out)
    (hex : ∃ s ∈ st, Fits f s) : ∃ s ∈ out, Fits f s := by
  induction steps generalizing st with
  | nil =>
    cases hcheck
    exact hex
  | cons op tail ih =>
    change (replayStep op st >>= fun next => replay tail next) = some out at hcheck
    cases hs : replayStep op st with
    | none => simp [hs] at hcheck
    | some nxt =>
      exact ih (by simpa [hs] using hcheck) (replayStep_sound hc hb hs hex)

theorem final_impossible (steps : List Step) (s : Board) (h : replay steps [s] = some []) :
    ¬ ∃ f, Compatible f ∧ Bounded f ∧ Fits f s := by
  rintro ⟨f,hc,hb,hs⟩
  simpa using replay_sound hc hb steps h ⟨s,by simp,hs⟩

end Kneser231319Search.Packed

namespace OMA.S_mo_231319
open Finset
open Kneser231319Search

def decode (n : Nat) : Finset (Fin 8) := univ.filter fun i => n.testBit i.val

theorem mem_decode (n : Nat) (i : Fin 8) : i ∈ decode n ↔ n.testBit i.val = true := by
  simp [decode]

def exceptionTriple : Finset (Fin 8) := {0,1,2}

theorem keyFacts : ∀ a ∈ keys, (decode a).card = 3 ∧ decode a ≠ exceptionTriple := by
  decide +kernel

private theorem disjoint_of_mask {a b : Nat} (h : a &&& b = 0) :
    Disjoint (decode a) (decode b) := by
  apply disjoint_left.mpr
  intro i ha hb
  have hbit := congrArg (fun x : Nat => x.testBit i.val) h
  simp [Nat.testBit_and,(mem_decode _ _).mp ha,(mem_decode _ _).mp hb] at hbit

private theorem flag_triangle : ∀ p ∈ trianglePairs, ∀ a ∈ keys, a = (248 ^^^ p) →
    (decode a) ∩ exceptionTriple = ∅ ∧ (decode a) ∩ (decode p) = ∅ := by
  decide +kernel

private theorem flag_star : ∀ p ∈ starPairs, ∀ a ∈ keys, a = (248 ^^^ p) →
    (decode a) ∩ exceptionTriple = ∅ ∧ (decode a) ∩ (decode p) = ∅ := by
  decide +kernel

private theorem initial_triangle_bits : ∀ q ∈ initial trianglePairs, ∀ v : Fin 8,
    v ∉ decode q.1 →
    (∀ p ∈ trianglePairs, q.1 = (248 ^^^ p) → v ∉ decode p) →
    q.2.testBit v.val = true := by
  decide +kernel

private theorem initial_star_bits : ∀ q ∈ initial starPairs, ∀ v : Fin 8,
    v ∉ decode q.1 →
    (∀ p ∈ starPairs, q.1 = (248 ^^^ p) → v ∉ decode p) →
    q.2.testBit v.val = true := by
  decide +kernel

theorem centers_of_normalized {S : Finset Vertex} (hs : independent S)
    (hfull : ∀ A ∈ triples, A ≠ exceptionTriple → (fiber S A).card = 4) :
    ∃ c : Nat → Fin 8, ∀ a ∈ keys, c a ∉ decode a ∧
      ∀ p, p.card = 2 ∧ Disjoint (decode a) p ∧ c a ∈ p → p ∈ fiber S (decode a) := by
  classical
  have starts : ∀ a ∈ keys,
      ∃ x ∉ decode a, ∀ p, p.card = 2 ∧ Disjoint (decode a) p ∧ x ∈ p →
        p ∈ fiber S (decode a) := by
    intro a ha
    obtain ⟨h3,hB⟩ := keyFacts a ha
    obtain ⟨x,hx,he⟩ := fiber_four_star hs h3 (hfull _ (mem_triples.mpr h3) hB)
    exact ⟨x,hx,fun p hp => (he p).mpr hp⟩
  let c : Nat → Fin 8 := fun a => if ha : a ∈ keys then Classical.choose (starts a ha) else 0
  have cprop (a : Nat) (ha : a ∈ keys) :
      c a ∉ decode a ∧ ∀ p, p.card = 2 ∧ Disjoint (decode a) p ∧ c a ∈ p →
        p ∈ fiber S (decode a) := by
    simpa [c,ha] using Classical.choose_spec (starts a ha)
  exact ⟨c,cprop⟩

theorem model_of_centers {S : Finset Vertex} (hs : independent S)
    (ps : List Nat) (hps : ps = trianglePairs ∨ ps = starPairs)
    (hpair : ∀ p ∈ ps, decode p ∈ fiber S exceptionTriple)
    (c : Nat → Fin 8) (cprop : ∀ a ∈ keys, c a ∉ decode a ∧
      ∀ p, p.card = 2 ∧ Disjoint (decode a) p ∧ c a ∈ p → p ∈ fiber S (decode a)) :
    Compatible (fun a => (c a).val) ∧ Bounded (fun a => (c a).val) ∧
    Holds (fun a => (c a).val) (initial ps) := by
  refine ⟨?_,fun a => (c a).isLt,?_⟩
  · intro a ha b hb hab
    have h := disjoint_stars_forbid hs (mem_triples.mpr (keyFacts a ha).1)
      (mem_triples.mpr (keyFacts b hb).1) (disjoint_of_mask hab)
      (cprop a ha).2 (cprop b hb).2 (cprop a ha).1 (cprop b hb).1
    exact h.imp (mem_decode _ _).mp (mem_decode _ _).mp
  · intro a d hd
    have ha := initial_valid ps a d hd
    have hdP (p : Nat) (hp : p ∈ ps) (he : a = (248 ^^^ p)) : c a ∉ decode p := by
      have hf : (decode a) ∩ exceptionTriple = ∅ ∧ (decode a) ∩ decode p = ∅ := by
        rcases hps with rfl | rfl
        · exact flag_triangle p hp a ha he
        · exact flag_star p hp a ha he
      exact exceptional_pair_forbid hs (mem_triples.mpr (keyFacts a ha).1)
        (disjoint_iff_inter_eq_empty.mpr hf.1) (disjoint_iff_inter_eq_empty.mpr hf.2)
        (hpair p hp) (cprop a ha).2
    rcases hps with rfl | rfl
    · exact initial_triangle_bits (a,d) hd (c a) (cprop a ha).1 hdP
    · exact initial_star_bits (a,d) hd (c a) (cprop a ha).1 hdP

/-- The numerical constraints have a model whenever there is a normalized
size-223 graph family with the specified exceptional fiber. -/
theorem model_of_normalized {S : Finset Vertex} (hs : independent S)
    (hfull : ∀ A ∈ triples, A ≠ exceptionTriple → (fiber S A).card = 4)
    (ps : List Nat) (hps : ps = trianglePairs ∨ ps = starPairs)
    (hpair : ∀ p ∈ ps, decode p ∈ fiber S exceptionTriple) :
    ∃ f, Compatible f ∧ Bounded f ∧ Holds f (initial ps) := by
  classical
  obtain ⟨c,hc⟩ := centers_of_normalized hs hfull
  exact ⟨_,model_of_centers hs ps hps hpair c hc⟩

end OMA.S_mo_231319

namespace OMA.S_mo_231319
open Finset

/-- Simultaneously normalize the exceptional triple and a prescribed ordered
tuple of distinct points outside it. -/
theorem normalize_anchors (B : Finset (Fin 8)) (hB : B.card = 3)
    {k : Nat} (hk : k ≤ 5) (g : Fin k → Fin 8) (hg : Function.Injective g)
    (hgo : ∀ i, g i ∉ B) :
    ∃ e : Equiv.Perm (Fin 8), B.map e.toEmbedding = exceptionTriple ∧
        ∀ i : Fin k, e (g i) = ⟨3 + i.val,by omega⟩ := by
  classical
  let b := (B.equivFinOfCardEq hB).symm
  let left : Fin 3 ⊕ Fin k → Fin 8 := Sum.elim (fun i => (b i).val) g
  let right : Fin 3 ⊕ Fin k → Fin 8 :=
    Sum.elim (fun i => ⟨i.val,by omega⟩) (fun i => ⟨3+i.val,by omega⟩)
  have hl : Function.Injective left := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (b.injective (Subtype.ext h))
    · change (b i).val = g j at h
      exact (hgo j (h ▸ (b i).property)).elim
    · change g i = (b j).val at h
      exact (hgo i (h.symm ▸ (b j).property)).elim
    · exact congrArg Sum.inr (hg h)
  have hr : Function.Injective right := by
    rintro (i|i) (j|j) h
    · have h' : i.val = j.val := congrArg (fun y : Fin 8 => y.val) h
      exact congrArg Sum.inl (Fin.ext h')
    · have h' : i.val = 3+j.val := congrArg (fun y : Fin 8 => y.val) h
      omega
    · have h' : 3+i.val = j.val := congrArg (fun y : Fin 8 => y.val) h
      omega
    · have h' : 3+i.val = 3+j.val := congrArg (fun y : Fin 8 => y.val) h
      exact congrArg Sum.inr (Fin.ext (by omega))
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair left right hl hr
  have eint (i : Fin 3) : e (b i).val = ⟨i.val,by omega⟩ := he (Sum.inl i)
  have B0 : B.map e.toEmbedding = exceptionTriple := by
    have hmem0 : ∀ i : Fin 3, (⟨i.val,Nat.lt_trans i.isLt (by decide)⟩ : Fin 8) ∈ exceptionTriple := by decide +kernel
    have hsub : B.map e.toEmbedding ⊆ exceptionTriple := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      obtain ⟨i,hi⟩ := b.surjective ⟨x,hx⟩
      have hi' : (b i).val = x := congrArg Subtype.val hi
      have hd : e x = ⟨i.val,by omega⟩ := hi' ▸ eint i
      exact hd.symm ▸ hmem0 i
    apply eq_of_subset_of_card_le hsub
    rw [card_map,hB]
    decide +kernel
  exact ⟨e,B0,fun i => he (Sum.inr i)⟩

end OMA.S_mo_231319

namespace OMA.S_mo_231319
open Finset
open Kneser231319Search

theorem relabel_full {S : Finset Vertex} {B : Finset (Fin 8)}
    (e : Equiv.Perm (Fin 8))
    (hfull : ∀ A ∈ triples, A ≠ B → (fiber S A).card = 4) :
    ∀ A ∈ triples, A ≠ B.map e.toEmbedding → (fiber (relabel e S) A).card = 4 := by
  intro A ha hn
  let orig := A.map e.symm.toEmbedding
  have ho : orig.map e.toEmbedding = A := by
    ext v
    simp [orig,mem_map_equiv]
  rw [← ho,fiber_relabel,card_map]
  apply hfull
  · apply mem_triples.mpr
    simpa only [orig,card_map] using mem_triples.mp ha
  · intro he
    exact hn (ho.symm.trans (congrArg (fun C => C.map e.toEmbedding) he))

private theorem outside_of_pair {S : Finset Vertex} (hs : independent S)
    {B : Finset (Fin 8)} {a b : Fin 8} (hpair : ({a,b} : Finset (Fin 8)) ∈ fiber S B) :
    a ∉ B ∧ b ∉ B := by
  have hdis := (hs.1 _ (mem_fiber.mp hpair)).2.2
  exact ⟨fun ha => disjoint_left.mp hdis ha (by simp),fun hb => disjoint_left.mp hdis hb (by simp)⟩

private theorem decode_triangle :
    decode 24 = {3,4} ∧ decode 40 = {3,5} ∧ decode 48 = {4,5} := by decide +kernel
private theorem decode_star :
    decode 24 = {3,4} ∧ decode 40 = {3,5} ∧ decode 72 = {3,6} := by decide +kernel

/-- Any counterexample of size at least 223 relabels to one of the two
exceptional-fiber profiles used by the finite checker. -/
theorem normalized_family {S : Finset Vertex} (hS : independent S) (hn : 223 ≤ S.card) :
    ∃ R : Finset Vertex, independent R ∧
      (∀ A ∈ triples, A ≠ exceptionTriple → (fiber R A).card = 4) ∧
      ∃ ps : List Nat, (ps = trianglePairs ∨ ps = starPairs) ∧
        ∀ p ∈ ps, decode p ∈ fiber R exceptionTriple := by
  classical
  obtain ⟨T,_,hT,_,B,hB,h3,hfull⟩ := one_exception_of_large hS hn
  rcases fiber_three_shape hT h3 with ⟨x,a,b,hax,hbx,hab,he⟩ | ⟨x,a,b,c,hax,hbx,hcx,hab,hac,hbc,he⟩
  · have hpair1 : ({x,a} : Finset (Fin 8)) ∈ fiber T B := by simp [he]
    have hpair2 : ({x,b} : Finset (Fin 8)) ∈ fiber T B := by simp [he]
    obtain ⟨hx,ha⟩ := outside_of_pair hT hpair1
    have hb := (outside_of_pair hT hpair2).2
    let g : Fin 3 → Fin 8 := fun i => if i = 0 then x else if i = 1 then a else b
    have hgi : Function.Injective g := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp [g,hax,hbx,hab,hax.symm,hbx.symm,hab.symm] at *
    have hgo : ∀ i, g i ∉ B := by
      intro i
      fin_cases i <;> first | simpa [g] using hx | simpa [g] using ha | simpa [g] using hb
    obtain ⟨e,hE,hm⟩ := normalize_anchors B (mem_triples.mp hB) (by decide : 3 ≤ 5) g hgi hgo
    have ex : e x = 3 := hm 0
    have ea : e a = 4 := hm 1
    have eb : e b = 5 := hm 2
    refine ⟨relabel e T,independent_relabel e hT,?_,trianglePairs,Or.inl rfl,?_⟩
    · simpa only [hE] using relabel_full e hfull
    · intro p hp
      rw [← hE,fiber_relabel,he]
      simp only [trianglePairs,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact mem_map.mpr ⟨{x,a},by simp,by simp [map_insert,ex,ea,decode_triangle.1]⟩
      · exact mem_map.mpr ⟨{x,b},by simp,by simp [map_insert,ex,eb,decode_triangle.2.1]⟩
      · exact mem_map.mpr ⟨{a,b},by simp,by simp [map_insert,ea,eb,decode_triangle.2.2]⟩
  · have hpair1 : ({x,a} : Finset (Fin 8)) ∈ fiber T B := by simp [he]
    have hpair2 : ({x,b} : Finset (Fin 8)) ∈ fiber T B := by simp [he]
    have hpair3 : ({x,c} : Finset (Fin 8)) ∈ fiber T B := by simp [he]
    obtain ⟨hx,ha⟩ := outside_of_pair hT hpair1
    have hb := (outside_of_pair hT hpair2).2
    have hc := (outside_of_pair hT hpair3).2
    let g : Fin 4 → Fin 8 := fun i => if i = 0 then x else if i = 1 then a else if i = 2 then b else c
    have hgi : Function.Injective g := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp [g,hax,hbx,hcx,hab,hac,hbc,hax.symm,hbx.symm,hcx.symm,hab.symm,hac.symm,hbc.symm] at *
    have hgo : ∀ i, g i ∉ B := by
      intro i
      fin_cases i <;> first | simpa [g] using hx | simpa [g] using ha | simpa [g] using hb | simpa [g] using hc
    obtain ⟨e,hE,hm⟩ := normalize_anchors B (mem_triples.mp hB) (by decide : 4 ≤ 5) g hgi hgo
    have ex : e x = 3 := hm 0
    have ea : e a = 4 := hm 1
    have eb : e b = 5 := hm 2
    have ec : e c = 6 := hm 3
    refine ⟨relabel e T,independent_relabel e hT,?_,starPairs,Or.inr rfl,?_⟩
    · simpa only [hE] using relabel_full e hfull
    · intro p hp
      rw [← hE,fiber_relabel,he]
      simp only [starPairs,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact mem_map.mpr ⟨{x,a},by simp,by simp [map_insert,ex,ea,decode_star.1]⟩
      · exact mem_map.mpr ⟨{x,b},by simp,by simp [map_insert,ex,eb,decode_star.2.1]⟩
      · exact mem_map.mpr ⟨{x,c},by simp,by simp [map_insert,ex,ec,decode_star.2.2]⟩

end OMA.S_mo_231319

namespace OMA.S_mo_231319
open Finset
open Kneser231319Search

def encode (A : Finset (Fin 8)) : Nat := ∑ i ∈ A, 2^i.val

private theorem decode_encode (A : Finset (Fin 8)) : decode (encode A) = A := by
  have h : ∀ A ∈ (univ : Finset (Fin 8)).powerset, decode (encode A) = A := by decide +kernel
  exact h _ (mem_powerset.mpr (subset_univ _))

private theorem encode_key (A : Finset (Fin 8)) (h : A.card = 3) (hn : A ≠ exceptionTriple) :
    encode A ∈ keys := by
  have ch : ∀ A ∈ (univ : Finset (Fin 8)).powerset,
      A.card = 3 → A ≠ exceptionTriple → encode A ∈ keys := by decide +kernel
  exact ch A (mem_powerset.mpr (subset_univ _)) h hn

private theorem encode_decode_key : ∀ a ∈ keys, encode (decode a) = a := by decide +kernel

private theorem map_fixed_of (e : Equiv.Perm (Fin 8)) (A : Finset (Fin 8))
    (h : ∀ i ∈ A, e i = i) : A.map e.toEmbedding = A := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,hji⟩ := mem_map.mp hi
    have hi' : j = i := (h j hj).symm.trans hji
    exact hi' ▸ hj
  · intro hi
    exact mem_map.mpr ⟨i,hi,h i hi⟩

private theorem inv_map (e : Equiv.Perm (Fin 8)) (A : Finset (Fin 8)) :
    (A.map e.symm.toEmbedding).map e.toEmbedding = A := by
  ext i
  simp [mem_map_equiv]

private theorem triple_members : ∀ i : Fin 8, i ∈ exceptionTriple ↔ i.val < 3 := by decide +kernel

private theorem map_exception (e : Equiv.Perm (Fin 8)) (fix : ∀ x, 3 ≤ x.val → e x = x) :
    exceptionTriple.map e.toEmbedding = exceptionTriple := by
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨j,hj,hji⟩ := mem_map.mp hi
    apply (triple_members _).mpr
    by_contra hn
    have hej : e j = e i := hji.trans (fix _ (by omega)).symm
    have h := (triple_members _).mp (e.injective hej ▸ hj)
    omega
  · simp

private theorem triangle_pair_outside : ∀ p ∈ trianglePairs, ∀ i ∈ decode p, 3 ≤ i.val := by decide +kernel
private theorem star_pair_outside : ∀ p ∈ starPairs, ∀ i ∈ decode p, 3 ≤ i.val := by decide +kernel
private theorem anchor_keys : 224 ∈ keys ∧ 208 ∈ keys ∧ 200 ∈ keys ∧ 176 ∈ keys := by decide +kernel
private theorem anchor_outside : ∀ a ∈ ([224,208,200,176] : List Nat), ∀ i ∈ decode a, 3 ≤ i.val := by
  decide +kernel

/-- Any feasible exceptional-fiber model can be moved to one of the five
canonical center-choice tuples without losing feasibility. -/
theorem canonical_model {S : Finset Vertex} (hs : independent S)
    (hfull : ∀ A ∈ triples, A ≠ exceptionTriple → (fiber S A).card = 4)
    (ps : List Nat) (hps : ps = trianglePairs ∨ ps = starPairs)
    (hpair : ∀ p ∈ ps, decode p ∈ fiber S exceptionTriple) :
    ∃ c : Nat → Fin 8, Compatible (fun a => (c a).val) ∧ Bounded (fun a => (c a).val) ∧
      Holds (fun a => (c a).val) (initial ps) ∧
      (c 224,c 208,c (if ps = trianglePairs then 200 else 176)) ∈ centerCases := by
  obtain ⟨c,hc⟩ := centers_of_normalized hs hfull
  obtain ⟨_,hb,hH⟩ := model_of_centers hs ps hps hpair c hc
  let z := if ps = trianglePairs then 200 else 176
  have hl : (c 224).val < 3 ∧ (c 208).val < 3 ∧ (c z).val < 3 := by
    rcases hps with rfl | rfl
    · simpa [z] using triangle_centers_small hH hb
    · have hne : starPairs ≠ trianglePairs := by decide +kernel
      simpa [z,hne] using star_centers_small hH hb
  obtain ⟨e,he,hpat⟩ := normalize_center_choices _ _ _ hl.1 hl.2.1 hl.2.2
  have heB := map_exception e he
  have hep : ∀ p ∈ ps, (decode p).map e.toEmbedding = decode p := by
    intro p hp
    apply map_fixed_of
    intro i hi
    apply he
    rcases hps with rfl | rfl
    · exact triangle_pair_outside p hp i hi
    · exact star_pair_outside p hp i hi
  have pairs' : ∀ p ∈ ps, decode p ∈ fiber (relabel e S) exceptionTriple := by
    intro p hp
    rw [← heB,fiber_relabel]
    exact mem_map.mpr ⟨decode p,hpair p hp,hep p hp⟩
  let base (a : Nat) := encode ((decode a).map e.symm.toEmbedding)
  let cn (a : Nat) : Fin 8 := e (c (base a))
  have baseDecode (a : Nat) : decode (base a) = (decode a).map e.symm.toEmbedding := decode_encode _
  have baseKey (a : Nat) (ha : a ∈ keys) : base a ∈ keys := by
    apply encode_key
    · rw [card_map]
      exact (keyFacts a ha).1
    · intro h
      have hm := congrArg (fun P : Finset (Fin 8) => P.map e.toEmbedding) h
      rw [inv_map,heB] at hm
      exact (keyFacts a ha).2 hm
  have hcn : ∀ a ∈ keys, cn a ∉ decode a ∧
      ∀ p, p.card = 2 ∧ Disjoint (decode a) p ∧ cn a ∈ p →
        p ∈ fiber (relabel e S) (decode a) := by
    intro a ha
    have hh := hc (base a) (baseKey a ha)
    refine ⟨?_,?_⟩
    · intro hca
      apply hh.1
      rw [baseDecode]
      exact mem_map.mpr ⟨cn a,hca,e.symm_apply_apply _⟩
    · intro p hp
      let orig := p.map e.symm.toEmbedding
      have hdo : Disjoint (decode (base a)) orig := by
        rw [baseDecode]
        exact (disjoint_map _).2 hp.2.1
      have hmem : c (base a) ∈ orig := mem_map.mpr ⟨cn a,hp.2.2,e.symm_apply_apply _⟩
      have hop : orig ∈ fiber S (decode (base a)) := hh.2 orig ⟨by simpa [orig] using hp.1,hdo,hmem⟩
      have hm : (decode (base a)).map e.toEmbedding = decode a := by rw [baseDecode,inv_map]
      rw [← hm,fiber_relabel]
      exact mem_map.mpr ⟨orig,hop,inv_map e p⟩
  obtain ⟨hc1,hc2,hc3⟩ := model_of_centers (independent_relabel e hs) ps hps pairs' cn hcn
  have base_fix (a : Nat) (ha : a ∈ keys) (hex : a ∈ ([224,208,200,176] : List Nat)) : base a = a := by
    have hd : (decode a).map e.symm.toEmbedding = decode a := by
      apply map_fixed_of
      intro i hi
      have hi' := he i (anchor_outside a hex i hi)
      exact e.symm_apply_eq.mpr hi'.symm
    exact (congrArg encode hd).trans (encode_decode_key a ha)
  have hz : z = 200 ∨ z = 176 := by dsimp [z]; split <;> simp
  have b224 := base_fix 224 anchor_keys.1 (by simp)
  have b208 := base_fix 208 anchor_keys.2.1 (by simp)
  have bz : base z = z := by
    rcases hz with h | h
    · rw [h]; exact base_fix 200 anchor_keys.2.2.1 (by simp)
    · rw [h]; exact base_fix 176 anchor_keys.2.2.2 (by simp)
  refine ⟨cn,hc1,hc2,hc3,?_⟩
  change (cn 224,cn 208,cn z) ∈ centerCases
  simpa only [cn,b224,b208,bz] using hpat

end OMA.S_mo_231319
