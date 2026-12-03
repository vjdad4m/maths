import MycielskiDiameter

namespace MycielskiRadiusRows
open SimpleGraph MycielskiGrowth MycielskiDiameter Finset
open scoped ENat

noncomputable def eccentricity {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) := univ.sup (G.dist x)
noncomputable def radius {V : Type*} [Fintype V] (G : SimpleGraph V) := sInf (Set.range (eccentricity G))

theorem radius_le_two (n : ℕ) : radius (family (n+1)) ≤ 2 := by
  let G := family (n+1)
  have small : eccentricity G apex ≤ 2 := by
    apply Finset.sup_le
    intro w _
    have a : G.edist apex w ≤ 2 := edist_le_two (family_close (n+1) apex w)
    have b := ((family_connected (n+1)).preconnected apex w).coe_dist_eq_edist
    rw [← b] at a
    exact_mod_cast a
  exact (Nat.sInf_le (s:=Set.range (eccentricity G)) ⟨apex,rfl⟩).trans small

/-- Bounded radius does not bound the chromatic number, even for
connected triangle-free graphs. -/
theorem arbitrary_chromatic_at_radius_two (n : ℕ) :
    (family (n+1)).Connected ∧ TriangleFree (family (n+1)) ∧
    radius (family (n+1)) ≤ 2 ∧
    (family (n+1)).chromaticNumber = ((n+3:ℕ):ℕ∞) := by
  refine ⟨family_connected _,family_trianglefree _,radius_le_two n,?_⟩
  rw [family_chromatic]
  exact_mod_cast (show n+1+2=n+3 by omega)

theorem row5528 :
    (family 3).Connected ∧ TriangleFree (family 3) ∧
    2*radius (family 3) < (family 3).chromaticNumber.toNat := by
  obtain ⟨c,t,r,k⟩ := arbitrary_chromatic_at_radius_two 2
  change radius (family 3) ≤ 2 at r
  refine ⟨c,t,?_⟩
  rw [k]
  simpa using (show 2*radius (family 3)<5 by omega)

theorem row5538 :
    (family 2).Connected ∧ TriangleFree (family 2) ∧
    radius (family 2)+1 < (family 2).chromaticNumber.toNat := by
  obtain ⟨c,t,r,k⟩ := arbitrary_chromatic_at_radius_two 1
  change radius (family 2) ≤ 2 at r
  refine ⟨c,t,?_⟩
  rw [k]
  simpa using (show radius (family 2)+1<4 by omega)

#print axioms arbitrary_chromatic_at_radius_two
#print axioms row5528
#print axioms row5538
end MycielskiRadiusRows
