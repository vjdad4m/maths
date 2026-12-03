import LapSpectrumReflection
import Mathlib.Analysis.Matrix.Spectrum

open Finset Matrix Polynomial SimpleGraph Module.End
open scoped ENNReal
namespace LapComplement
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For real Hermitian matrices the two notions of multiplicity agree. -/
theorem symmetric_multiplicity (A : Matrix V V ℝ) (hA : A.IsHermitian) (a : ℝ) :
    A.charpoly.rootMultiplicity a = Module.finrank ℝ (eigenspace A.toLin' a) := by
  classical
  let e := WithLp.linearEquiv 2 ℝ (V→ℝ)
  let T := Matrix.toLpLin 2 2 A
  have act (x : EuclideanSpace ℝ V) : e (T x) = A.toLin' (e x) := rfl
  let E := eigenspace T a
  let F := eigenspace A.toLin' a
  have eqv : E ≃ₗ[ℝ] F :=
    { toFun := fun x => ⟨e x, mem_eigenspace_iff.mpr (by
        rw [←act]
        exact ((congrArg e ((mem_eigenspace_iff).mp x.property))).trans (e.map_smul a x))⟩
      invFun := fun x => ⟨e.symm x, mem_eigenspace_iff.mpr (by
        apply e.injective
        rw [act,e.apply_symm_apply,e.map_smul,e.apply_symm_apply]
        exact (mem_eigenspace_iff).mp x.property)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x)
      map_add' := fun x y => Subtype.ext (e.map_add x y)
      map_smul' := fun c x => Subtype.ext (e.map_smul c x) }
  have hT : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  have hp : T.charpoly=A.charpoly := Matrix.charpoly_toLin A (PiLp.basisFun 2 ℝ V)
  have hc := hT.card_filter_eigenvalues_eq (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) a
  rw [←eqv.finrank_eq,←count_roots,←hp,hT.roots_charpoly_eq_eigenvalues finrank_euclideanSpace,
    Multiset.count_map]
  simpa only [Function.comp_apply,RCLike.ofReal_real_eq_id,id_eq,eq_comm,Finset.card,Finset.filter_val,E] using hc

variable (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]

theorem order_root_multiplicity [Nonempty V] :
    (G.lapMatrix ℝ).charpoly.rootMultiplicity (Fintype.card V:ℝ) + 1 =
      Fintype.card Gᶜ.ConnectedComponent := by
  rw [symmetric_multiplicity _ (G.isHermitian_lapMatrix (R:=ℝ))]
  exact order_eigenspace_finrank G

theorem reflected_root_multiplicity (a : ℝ) (ha : a≠0) (hn : a≠(Fintype.card V:ℝ)) :
    (G.lapMatrix ℝ).charpoly.rootMultiplicity a =
      (Gᶜ.lapMatrix ℝ).charpoly.rootMultiplicity ((Fintype.card V:ℝ)-a) := by
  rw [symmetric_multiplicity _ (G.isHermitian_lapMatrix (R:=ℝ)),
    symmetric_multiplicity _ (Gᶜ.isHermitian_lapMatrix (R:=ℝ)),reflect_eigenspace G a ha hn]

#print axioms order_root_multiplicity
#print axioms reflected_root_multiplicity
end LapComplement
