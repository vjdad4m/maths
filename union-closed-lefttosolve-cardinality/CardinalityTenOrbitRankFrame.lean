import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape)

def rankAbsent (n k : ℕ) : List (ℕ×Bool) :=
  (((List.range (2^n)).filter fun a => decide (rank n a = k)).map fun a => (a,false))

theorem mem_rankAbsent {n k a : ℕ} {b : Bool} :
    (a,b)∈rankAbsent n k ↔ a<2^n ∧ rank n a=k ∧ b=false := by
  unfold rankAbsent
  constructor
  · intro h
    obtain ⟨z,hz,h⟩ := List.mem_map.mp h
    have ae : z=a := congrArg Prod.fst h
    have be : false=b := congrArg Prod.snd h
    subst z
    have u := List.mem_filter.mp hz
    exact ⟨List.mem_range.mp u.1,of_decide_eq_true u.2,be.symm⟩
  · rintro ⟨bnd,h,rfl⟩
    exact List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨List.mem_range.mpr bnd,decide_eq_true h⟩,rfl⟩

theorem rewire_rankAbsent {n k : ℕ} (p : MaskRewire n) (hp : rewireValid p) :
    ((rankAbsent n k).map (fixedRelabel p)).toFinset =
      (rankAbsent n k).toFinset := by
  ext ⟨a,b⟩
  simp only [List.mem_toFinset]
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,hu,h⟩ := List.mem_map.mp h
    obtain ⟨bound,r,e⟩ := mem_rankAbsent.mp hu
    obtain ⟨ea,eb⟩ := Prod.mk.inj h
    subst a
    subst b
    have wr : rank n (rewireMask p u) = rank n u := rewire_rank p hp u bound
    exact mem_rankAbsent.mpr ⟨rewire_bound p u,wr.trans r,e⟩
  · intro h
    obtain ⟨bnd,r,rfl⟩ := mem_rankAbsent.mp h
    obtain ⟨u,ub,eq⟩ := rewire_surj p hp bnd
    have wr : rank n (rewireMask p u) = rank n u := rewire_rank p hp u ub
    refine List.mem_map.mpr ⟨(u,false),mem_rankAbsent.mpr ⟨ub,?_,rfl⟩,?_⟩
    · rw [eq,r] at wr
      exact wr.symm
    · exact Prod.ext eq rfl

private theorem map_respects_toFinset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) {S T : List α} (h : S.toFinset = T.toFinset) :
    (S.map f).toFinset = (T.map f).toFinset := by
  ext z
  simp only [List.mem_toFinset,List.mem_map]
  have e (u) : u∈S ↔ u∈T := by simp [← List.mem_toFinset,h]
  simp only [e]

/-- An already excluded rank is invariant under relabeling. Check the
additional branch assumptions only, not every excluded mask at every orbit. -/
theorem orbitChoiceRankFrame_sound {n : ℕ} (s : OmissionShape) (S L : List (ℕ×Bool))
    (a k : ℕ) (q : ℕ × MaskRewire n) (bound : ∀ b∈S, b.1<2^n)
    (frame : orbitFixedPacked S = orbitFixedPacked (L ++ rankAbsent n k))
    (fast : orbitChoiceFast s L a q) : orbitChoiceValid s S a q := by
  refine ⟨fast.1,fast.2.1,fast.2.2.1,bound,?_⟩
  have e := orbitFixedPacked_eq_toFinset frame
  calc
    (S.map (fixedRelabel q.2)).toFinset =
        ((L ++ rankAbsent n k).map (fixedRelabel q.2)).toFinset := map_respects_toFinset _ e
    _ = (L ++ rankAbsent n k).toFinset := by
      rw [List.map_append,List.toFinset_append,List.toFinset_append,
        orbitFixedPacked_eq_toFinset fast.2.2.2,
        rewire_rankAbsent q.2 fast.2.2.1.1.1]
    _ = S.toFinset := e.symm

#print axioms orbitChoiceRankFrame_sound
end UnionClosedBoundary.FiniteMask
