import CardinalityFiniteSingleCore
import CardinalityUpperSquare
import CardinalityTenCompleteStrong

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape)
variable {V : Type*} [DecidableEq V]

def elevenSquareShape : OmissionShape := [(1,0),(1,0),(1,8)]

private theorem point_of_slot_eleven {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (i : Fin 11) :
    ∃ x∈U, E.f {x} = 2^i.val := by
  have p : 2^i.val < (2:ℕ)^11 := Nat.pow_lt_pow_right (by decide) i.isLt
  obtain ⟨A,aU,ea⟩ := E.surj _ p
  have r := E.rank _ aU
  rw [ea,←code_singleton i,decode_code,card_singleton] at r
  obtain ⟨x,rfl⟩ := card_eq_one.mp r.symm
  exact ⟨x,aU (mem_singleton_self x),ea⟩

private theorem elevenSquareCodeCheck : ∀ u ∈ List.range 2048,
    allowsShape 11 elevenSquareShape u=true → u.testBit 2=true →
    u=2044 ∨ u=2045 ∨ u=2046 ∨ u=2047 := by decide +kernel

private theorem elevenSquareCodeBit (u : ℕ)
    (h : u=2044 ∨ u=2045 ∨ u=2046 ∨ u=2047) (i : Fin 11)
    (i0 : i≠0) (i1 : i≠1) : u.testBit i.val=true := by
  rcases h with rfl|rfl|rfl|rfl
  · exact (show ∀ j : Fin 11, j≠0 → j≠1 → (2044:ℕ).testBit j.val=true by decide) i i0 i1
  · exact (show ∀ j : Fin 11, j≠0 → j≠1 → (2045:ℕ).testBit j.val=true by decide) i i0 i1
  · exact (show ∀ j : Fin 11, j≠0 → j≠1 → (2046:ℕ).testBit j.val=true by decide) i i0 i1
  · exact (show ∀ j : Fin 11, j≠0 → j≠1 → (2047:ℕ).testBit j.val=true by decide) i i0 i1

/-- A single nine-slot block with two optional singleton coordinates
reduces to the complete ten-point result without a search. -/
theorem cardinalityWeighted_eleven_omit_square
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (sh : E.shape=elevenSquareShape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card := by
  classical
  obtain ⟨a,aU,ea⟩ := point_of_slot_eleven E 0
  obtain ⟨b,bU,eb⟩ := point_of_slot_eleven E 1
  obtain ⟨z,zU,ez⟩ := point_of_slot_eleven E 2
  have ab : a≠b := by intro h; rw [h,eb] at ea; contradiction
  have az : a≠z := by intro h; rw [h,ez] at ea; contradiction
  have bz : b≠z := by intro h; rw [h,ez] at eb; contradiction
  have kn (x : V) (xU : x∈U) (i : Fin 11) (ex : E.f {x}=2^i.val)
      (m : ℕ) (mk : m∈(shapeKnown 11 E.shape).toFinset)
      (mc : (decode 11 m).card=10) (mb : m.testBit i.val=false) : U.erase x∈F := by
    obtain ⟨A,aF,ae⟩ := mem_image.mp (E.known mk)
    have ca := E.rank _ (hsub _ aF)
    rw [ae,mc] at ca
    have no : x∉A := by
      intro h
      have v := (mem_point_iff_bit E x xU i ex A (hsub _ aF)).mp h
      rw [ae,mb] at v
      contradiction
    have ss : A⊆U.erase x := by
      intro y yA
      exact mem_erase.mpr ⟨fun e => no (e ▸ yA),hsub _ aF yA⟩
    have eq := eq_of_subset_of_card_le ss (by rw [card_erase_of_mem xU,hU,←ca])
    exact eq ▸ aF
  have aF : U.erase a∈F := kn a aU 0 ea 2046 (by rw [sh]; decide) (by decide) (by decide)
  have bF : U.erase b∈F := kn b bU 1 eb 2045 (by rw [sh]; decide) (by decide) (by decide)
  refine cardinalityWeighted_cut_upper_square F U {z} a b htop hsub hu
    (singleton_subset_iff.mpr zU) (singleton_nonempty z) aU bU ab
    (by simpa only [mem_singleton] using az) (by simpa only [mem_singleton] using bz) aF bF ?_ ?_
  · intro A aF hit x xE
    have xU := (mem_erase.mp (mem_erase.mp xE).2).2
    have bx := (mem_erase.mp xE).1
    have ax := (mem_erase.mp (mem_erase.mp xE).2).1
    have zA : z∈A := by simpa [Finset.disjoint_singleton_left] using hit
    have is := (mem_point_iff_bit E z zU 2 ez A (hsub _ aF)).mp zA
    have al := E.allowed A aF
    rw [sh] at al
    have opts := elevenSquareCodeCheck _ (List.mem_range.mpr (E.bound A)) al is
    obtain ⟨i,ix⟩ := finite_mask_slot_of_point E x xU
    have i0 : i≠0 := by
      intro eq
      have ident := E.inj _ (singleton_subset_iff.mpr xU) _ (singleton_subset_iff.mpr aU)
        ((eq ▸ ix : E.f {x}=2^(0:Fin 11).val).trans ea.symm)
      exact ax (singleton_inj.mp ident)
    have i1 : i≠1 := by
      intro eq
      have ident := E.inj _ (singleton_subset_iff.mpr xU) _ (singleton_subset_iff.mpr bU)
        ((eq ▸ ix : E.f {x}=2^(1:Fin 11).val).trans eb.symm)
      exact bx (singleton_inj.mp ident)
    exact (mem_point_iff_bit E x xU i ix A (hsub _ aF)).mpr (elevenSquareCodeBit _ opts _ i0 i1)
  · intro G gn gc bound
    apply cardinalityWeighted_ten G gn gc
    rwa [card_sdiff_of_subset (singleton_subset_iff.mpr zU),hU,card_singleton] at bound

#print axioms cardinalityWeighted_eleven_omit_square
end UnionClosedBoundary.FiniteMask
