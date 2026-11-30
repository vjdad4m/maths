import CardinalitySevenComplete
import Mathlib.Tactic.Linarith

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- With a common point in every triple, disjoint pairs on the other seven
points force quintics, one per at most six ordered pairs. -/
theorem eight_common_triple_root_budget
    (F : Finset (Finset V)) (U : Finset V) (x : V) (hx : x ∈ U) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hroot : ∀ A ∈ F, A.card = 3 → x ∈ A) :
    let t := (F.filter (fun A => A.card = 3)).card
    t*t ≤ 11*t+6*(F.filter (fun A => A.card = 5)).card := by
  classical
  let T := F.filter (fun A => A.card = 3)
  let P := F.filter (fun A => A.card = 5)
  let W := U.erase x
  let L := T.image (fun A => A.erase x)
  have hw : W.card = 7 := by rw [card_erase_of_mem hx,hU]
  have data (A : Finset V) (hA : A ∈ L) : A ⊆ W ∧ A.card = 2 := by
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    obtain ⟨hBF,hB3⟩ := mem_filter.mp hB
    exact ⟨erase_subset_erase _ (hsub B hBF),by rw [card_erase_of_mem (hroot B hBF hB3),hB3]⟩
  have subF (A : Finset V) (hA : A ∈ L) : insert x A ∈ F := by
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    obtain ⟨hBF,hB3⟩ := mem_filter.mp hB
    rwa [insert_erase (hroot B hBF hB3)]
  have hL : L.card = T.card := by
    apply card_image_of_injOn
    intro A hA B hB h
    have h1 := hroot A (mem_filter.mp hA).1 (mem_filter.mp hA).2
    have h2 := hroot B (mem_filter.mp hB).1 (mem_filter.mp hB).2
    have he := congrArg (insert x) h
    rwa [insert_erase h1,insert_erase h2] at he
  let G (A : Finset V) := L.filter (fun B => Disjoint A B)
  have good (A : Finset V) (hA : A ∈ L) : L.card ≤ 11 + (G A).card := by
    obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (data A hA).2
    let R (v : V) := L.filter (fun B => v ∈ B)
    have cap (v : V) (hv : v ∈ W) : (R v).card ≤ 6 := by
      have z := card_le_card_of_injOn (fun B : Finset V => B.erase v)
        (s := R v) (t := (W.erase v).powersetCard 1)
        (fun B hB => by
          obtain ⟨hBL,hvB⟩ := mem_filter.mp hB
          exact mem_powersetCard.mpr ⟨erase_subset_erase _ (data B hBL).1,by
            rw [card_erase_of_mem hvB,(data B hBL).2]⟩)
        (fun B hB C hC e => by
          have q := congrArg (insert v) e
          rwa [insert_erase (mem_filter.mp hB).2,insert_erase (mem_filter.mp hC).2] at q)
      rw [card_powersetCard,card_erase_of_mem hv,hw] at z
      exact z
    have haA : a ∈ A := by rw [he]; exact mem_insert_self _ _
    have hbA : b ∈ A := by rw [he]; exact mem_insert_of_mem (mem_singleton_self _)
    have haa : A ∈ R a := mem_filter.mpr ⟨hA,haA⟩
    have hbb : A ∈ R b := mem_filter.mpr ⟨hA,hbA⟩
    have hboth : 1 ≤ (R a ∩ R b).card := card_pos.mpr ⟨A,mem_inter.mpr ⟨haa,hbb⟩⟩
    have cover : L ⊆ G A ∪ (R a ∪ R b) := by
      intro B hB
      by_cases hd : Disjoint A B
      · exact mem_union_left _ (mem_filter.mpr ⟨hB,hd⟩)
      · obtain ⟨v,hvA,hvB⟩ := Finset.not_disjoint_iff.mp hd
        rw [he,mem_insert,mem_singleton] at hvA
        rcases hvA with rfl|rfl
        · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hB,hvB⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hB,hvB⟩))
    have habu := card_union_add_card_inter (R a) (R b)
    have hbnd := (card_le_card cover).trans (card_union_le (G A) (R a ∪ R b))
    have ca := cap a ((data A hA).1 haA)
    have cb := cap b ((data A hA).1 hbA)
    omega
  let N := (L ×ˢ L).filter (fun q => Disjoint q.1 q.2)
  let im (q : Finset V × Finset V) := insert x (q.1 ∪ q.2)
  have props (q : Finset V × Finset V) (hq : q ∈ N) : im q ∈ P ∧ (q.1 ∪ q.2).card = 4 ∧ x ∉ q.1 ∪ q.2 := by
    obtain ⟨hb,hd⟩ := mem_filter.mp hq
    obtain ⟨hA,hB⟩ := mem_product.mp hb
    have h4 : (q.1 ∪ q.2).card = 4 := by rw [card_union_of_disjoint hd,(data _ hA).2,(data _ hB).2]
    have hxn : x ∉ q.1 ∪ q.2 := fun h => (notMem_erase x U)
      (union_subset (data _ hA).1 (data _ hB).1 h)
    have hf := hu _ (subF _ hA) _ (subF _ hB)
    have eq : insert x q.1 ∪ insert x q.2 = im q := by ext y; simp [im]
    exact ⟨mem_filter.mpr ⟨eq ▸ hf,by rw [show im q = insert x (q.1 ∪ q.2) from rfl,
      card_insert_of_notMem hxn,h4]⟩,h4,hxn⟩
  have fiber (A : Finset V) (hA : A ∈ P) : (N.filter (fun q => im q = A)).card ≤ 6 := by
    by_cases hnon : (N.filter (fun q => im q = A)).Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hnon,card_empty]
      decide
    obtain ⟨q,hq⟩ := hnon
    have hax : x ∈ A := by
      have e := (mem_filter.mp hq).2
      exact e ▸ mem_insert_self _ _
    have hi : (A.erase x).card ≤ 4 := by rw [card_erase_of_mem hax,(mem_filter.mp hA).2]
    have ht := card_le_card_of_injOn Prod.fst
      (s := N.filter (fun q => im q = A)) (t := (A.erase x).powersetCard 2)
      (fun q hq => by
        obtain ⟨hq,e⟩ := mem_filter.mp hq
        obtain ⟨hmem,_⟩ := mem_filter.mp hq
        have hL := (mem_product.mp hmem).1
        refine mem_powersetCard.mpr ⟨fun y hy => ?_,(data _ hL).2⟩
        exact mem_erase.mpr ⟨fun he => (props q hq).2.2 (mem_union_left _ (he ▸ hy)),
          e ▸ mem_insert_of_mem (mem_union_left _ hy)⟩)
      (fun q hq r hr he => by
        obtain ⟨hq,eq⟩ := mem_filter.mp hq
        obtain ⟨hr,er⟩ := mem_filter.mp hr
        have recover (q : Finset V × Finset V) (hq : q ∈ N) (h : im q = A) :
            (A.erase x) \ q.1 = q.2 := by
          have e : A.erase x = q.1 ∪ q.2 := by
            rw [← h,show im q = insert x (q.1 ∪ q.2) from rfl,erase_insert (props q hq).2.2]
          rw [e,union_comm,union_sdiff_cancel_right (mem_filter.mp hq).2.symm]
        exact Prod.ext he ((recover q hq eq).symm.trans (he ▸ recover r hr er)))
    rw [card_powersetCard] at ht
    exact ht.trans ((Nat.choose_le_choose 2 hi).trans_eq (by decide))
  have hbase := card_eq_sum_card_fiberwise (f := im) (s := N) (t := P) (fun q hq => (props q hq).1)
  have hi := sum_le_sum fiber
  rw [sum_const,nsmul_eq_mul] at hi
  have hN : N.card ≤ 6*P.card := by
    change (∑ A ∈ P, (N.filter (fun a => im a = A)).card) ≤ P.card * 6 at hi
    rw [← hbase,Nat.mul_comm] at hi
    exact hi
  have each : ∑ A ∈ L, L.card ≤ ∑ A ∈ L, (11 + (G A).card) := sum_le_sum good
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_const,nsmul_eq_mul] at each
  have hsum := card_eq_sum_card_fiberwise (f := Prod.fst) (s := N) (t := L)
    (fun q hq => (mem_product.mp (mem_filter.mp hq).1).1)
  have fibers (A : Finset V) (hA : A ∈ L) : (N.filter (fun q => q.1 = A)).card = (G A).card := by
    have eq : N.filter (fun q => q.1 = A) = ({A} : Finset (Finset V)) ×ˢ G A := by
      ext q
      simp only [N,G,mem_filter,mem_product,mem_singleton]
      constructor
      · rintro ⟨⟨⟨_,hq⟩,hd⟩,rfl⟩
        exact ⟨rfl,hq,hd⟩
      · rintro ⟨rfl,hq,hd⟩
        exact ⟨⟨⟨hA,hq⟩,hd⟩,rfl⟩
    rw [eq,card_product,card_singleton,one_mul]
  rw [sum_congr rfl fibers] at hsum
  change T.card*T.card ≤ 11*T.card+6*P.card
  rw [← hL]
  change L.card * L.card ≤ L.card * 11 + ∑ A ∈ L, (G A).card at each
  rw [← hsum] at each
  omega

#print axioms eight_common_triple_root_budget
end UnionClosedBoundary
