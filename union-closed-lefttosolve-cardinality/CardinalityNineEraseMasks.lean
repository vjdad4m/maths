import CardinalityNineMarkedOcticMap

namespace UnionClosedBoundary.NineMask
open Finset

def masksDeletingOne (d y : ℕ) : List ℕ :=
  ((List.range 9).filter fun i => y.testBit i).map (fun i => d ^^^ (1 <<< i))

theorem mask_xor_from_disjoint_union (a b c : ℕ) (e : a ||| b = c) (h : a &&& b = 0) :
    b = c ^^^ a := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h₁ := congrArg (fun n : ℕ => n.testBit i) e
  have h₂ := congrArg (fun n : ℕ => n.testBit i) h
  rw [Nat.testBit_or] at h₁
  rw [Nat.testBit_and] at h₂
  rw [Nat.testBit_xor,← h₁]
  cases aa : a.testBit i <;> cases bb : b.testBit i <;> simp [aa,bb] at h₁ h₂ ⊢

set_option maxRecDepth 14000 in
theorem singleton_mask_is_flag : ∀ a ∈ List.range 512, width a = 1 →
    a ∈ (List.range 9).map (fun i => 1 <<< i) := by decide +kernel

theorem flag_limit_rank : ∀ i ∈ List.range 9, (1 <<< i : ℕ) < 512 ∧ width (1 <<< i) = 1 :=
  by decide +kernel

end UnionClosedBoundary.NineMask

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

theorem encoded_difference_xor
    (D A : Finset V) (f : Finset V → ℕ) (hA : A ⊆ D) (zero : f ∅ = 0)
    (join : ∀ A B, f (A ∪ B) = f A ||| f B)
    (inter : ∀ A B, f (A ∩ B) = f A &&& f B) :
    f (D \ A) = f D ^^^ f A := by
  apply mask_xor_from_disjoint_union
  · rw [← join,union_comm,sdiff_union_of_subset hA]
  · have eq : A ∩ (D \ A) = ∅ := by ext x; simp
    rw [← inter,eq,zero]

theorem deletion_markers_card (F : Finset (Finset V)) (D : Finset V) :
    (D.filter (fun x => D.erase x ∈ F)).card =
      (F.filter (fun A => A ⊆ D ∧ A.card+1 = D.card)).card := by
  classical
  let Y := D.filter (fun x => D.erase x ∈ F)
  have e : Y.image (D.erase ·) = F.filter (fun A => A ⊆ D ∧ A.card+1 = D.card) := by
    ext A
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨hx,hf⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨hf,erase_subset _ _,?_⟩
      have p := card_pos.mpr ⟨x,hx⟩
      rw [card_erase_of_mem hx]
      omega
    · intro h
      obtain ⟨hA,aD,r⟩ := mem_filter.mp h
      have bal := card_sdiff_of_subset aD
      obtain ⟨x,hx⟩ := card_eq_one.mp (by omega : (D \ A).card = 1)
      have xd := (mem_sdiff.mp (hx.symm ▸ mem_singleton_self _)).1
      have h : D.erase x = D \ {x} := by ext q; simp [and_comm]
      have y : D.erase x = A := by rw [h,← hx,Finset.sdiff_sdiff_eq_self aD]
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨xd,y.symm ▸ hA⟩,y⟩
  rw [← e]
  symm
  apply card_image_of_injOn
  intro x hx y _ hxy
  change D.erase x = D.erase y at hxy
  by_contra! e
  have t : x ∈ D.erase y := mem_erase.mpr ⟨e,(mem_filter.mp hx).1⟩
  exact (notMem_erase x D) (hxy.symm ▸ t)

/-- Under any nine-point encoding, the family members obtained by deleting
one point from an arbitrary fixed subset D are exactly the masks formed
by xoring the single-bit markers with D. -/
theorem encode_delete_one_region_masks
    (F : Finset (Finset V)) (U D Y : Finset V) (f : Finset V → ℕ)
    (dU : D ⊆ U) (yD : Y ⊆ D)
    (hY : ∀ x, x ∈ Y ↔ x ∈ D ∧ D.erase x ∈ F)
    (lim : ∀ A, f A < 512) (rank : ∀ A ⊆ U, width (f A) = A.card)
    (surj : ∀ a < 512, ∃ A ⊆ U, f A = a)
    (join : ∀ A B, f (A ∪ B) = f A ||| f B)
    (inj : ∀ A ⊆ U, ∀ B ⊆ U, f A = f B → A = B)
    (inter : ∀ A B, f (A ∩ B) = f A &&& f B) :
    ∀ a, a ∈ masksDeletingOne (f D) (f Y) ↔
      a ∈ (F.filter (fun A => A ⊆ D ∧ A.card+1 = D.card)).image f := by
  classical
  have yU := yD.trans dU
  have e0 : f (∅ : Finset V) = 0 := widthZero _ (lim _) (rank _ (empty_subset _))
  have ff (A : Finset V) (hA : A ⊆ D) : f (D \ A) = f D ^^^ f A := by
    apply mask_xor_from_disjoint_union
    · rw [← join,union_comm,sdiff_union_of_subset hA]
    · have eq : A ∩ (D \ A) = ∅ := by ext x; simp
      rw [← inter,eq,e0]
  have er (x : V) : D.erase x = D \ {x} := by ext z; simp [and_comm]
  have member (x : V) (xU : x ∈ U) (i : ℕ) (eq : f {x} = (1 <<< i)) :
      (f Y).testBit i = true ↔ x ∈ Y := by
    rw [marker_bit_lookup,← eq,← inter]
    constructor
    · intro h
      have z : ({x} : Finset V) ∩ Y = {x} :=
        inj _ (inter_subset_right.trans yU) _ (singleton_subset_iff.mpr xU) h
      exact (mem_inter.mp (z.symm ▸ mem_singleton_self _)).2
    · intro h
      rw [inter_eq_left.mpr (singleton_subset_iff.mpr h)]
  intro a
  constructor
  · intro ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi,flag⟩ := List.mem_filter.mp hi
    obtain ⟨r,one⟩ := flag_limit_rank i hi
    obtain ⟨A,hA,code⟩ := surj _ r
    have w : A.card = 1 := by rw [← rank _ hA,code,one]
    obtain ⟨x,rfl⟩ := card_eq_one.mp w
    have xU := hA (mem_singleton_self _)
    have xy := (member x xU i code).mp flag
    obtain ⟨xD,xF⟩ := (hY x).mp xy
    have res : (D.erase x).card+1 = D.card := by
      have c := card_pos.mpr ⟨x,xD⟩
      rw [card_erase_of_mem xD]
      omega
    refine mem_image.mpr ⟨D.erase x,mem_filter.mpr ⟨xF,erase_subset _ _,res⟩,?_⟩
    rw [er,ff _ (singleton_subset_iff.mpr xD),code]
  · intro ha
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
    obtain ⟨hA,aD,sz⟩ := mem_filter.mp hA
    have c := card_sdiff_of_subset aD
    have h : (D \ A).card = 1 := by omega
    obtain ⟨x,hx⟩ := card_eq_one.mp h
    have xD := (mem_sdiff.mp (hx.symm ▸ mem_singleton_self _)).1
    have xU := dU xD
    have eq : D.erase x = A := by rw [er,← hx,Finset.sdiff_sdiff_eq_self aD]
    have xY := (hY x).mpr ⟨xD,eq.symm ▸ hA⟩
    have sub : ({x} : Finset V) ⊆ U := singleton_subset_iff.mpr xU
    have w : width (f ({x} : Finset V)) = 1 := by rw [rank _ sub,card_singleton]
    obtain ⟨i,hi,hi'⟩ := List.mem_map.mp (singleton_mask_is_flag (f {x})
      (List.mem_range.mpr (lim _)) w)
    refine List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨hi,(member x xU i hi'.symm).mpr xY⟩,?_⟩
    rw [← eq,er,ff _ (singleton_subset_iff.mpr xD),← hi']

#print axioms encode_delete_one_region_masks
end UnionClosedBoundary
