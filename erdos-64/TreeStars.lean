import TreeLadder
import TreeGraph

/-!
# The reversal and the within-star operators
On each star the two scalar parameters are the eigenvalues on the constants
and their orthogonal complement.
-/
namespace Erdos64.Tree
open Finset Matrix SimpleGraph Walks
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def flip : Kernel G.Dart := Matrix.of fun a b => if b = a.symm then 1 else 0

omit [Fintype V] [DecidableRel G.Adj] in
theorem flip_symm : (flip G)ᵀ = flip G := by
  ext i j
  have hh : i = j.symm ↔ j = i.symm := by
    constructor <;> intro he <;> rw [he,Dart.symm_symm]
  simp [flip,hh]

theorem flip_sq : flip G * flip G = 1 := by
  ext i j
  rw [Matrix.mul_apply,sum_eq_single_of_mem i.symm (mem_univ _)]
  · simp [flip,Matrix.one_apply,eq_comm]
  · intro j _ hj
    simp [flip,hj]

theorem flip_block : flip G * block G = transition G := by
  ext i j
  simp [transition,flip,Matrix.mul_apply,ite_mul]

def stars (u : ℝ) (f : V → ℝ) : Kernel G.Dart := Matrix.of fun i j =>
  f i.fst * (1 : Kernel G.Dart) i j + (u - f i.fst) * same G i j

theorem stars_symm (u : ℝ) (f : V → ℝ) : (stars G u f)ᵀ = stars G u f := by
  ext i j
  by_cases he : j.fst = i.fst
  · simp [stars,same,he,eq_comm,Matrix.one_apply]
    exact Or.inl (congrArg (fun x => G.degree x) he.symm)
  · have hh : j ≠ i := fun e => he (congrArg (fun a : G.Dart => a.fst) e)
    simp [stars,same,he,Ne.symm he,Matrix.one_apply,hh,Ne.symm hh]

theorem stars_mul (u : ℝ) (f : V → ℝ) (Y : Kernel G.Dart) (i j : G.Dart) :
    (stars G u f * Y) i j = f i.fst * Y i j + (u - f i.fst) * (same G * Y) i j := by
  calc
    _ = ((f i.fst • (1 : Kernel G.Dart) + (u - f i.fst) • same G) * Y) i j := by
      simp only [Matrix.mul_apply,stars,of_apply,add_apply,smul_apply,smul_eq_mul]
    _ = _ := by
      rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul]
      rfl

variable {G}

theorem same_stars (h : 3 ≤ G.minDegree) (u : ℝ) (f : V → ℝ) (i j : G.Dart) :
    (same G * stars G u f) i j = u * same G i j := by
  calc
    _ = (same G * (f i.fst • (1 : Kernel G.Dart) + (u - f i.fst) • same G)) i j := by
      rw [Matrix.mul_apply,Matrix.mul_apply]
      apply sum_congr rfl
      intro k _
      by_cases he : k.fst = i.fst
      · simp only [stars,of_apply,add_apply,smul_apply,smul_eq_mul,he]
      · simp [same,he]
    _ = _ := by
      rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,same_idem h]
      simp only [add_apply,smul_apply,smul_eq_mul]
      ring

theorem stars_product (h : 3 ≤ G.minDegree) (u v : ℝ) (f g : V → ℝ) :
    stars G u f * stars G v g = stars G (u*v) (fun x => f x * g x) := by
  ext i j
  rw [stars_mul,same_stars h]
  simp only [stars,of_apply]
  ring

theorem stars_fixed (h : 3 ≤ G.minDegree) (u : ℝ) (f : V → ℝ)
    (v : G.Dart → ℝ) (hv : same G *ᵥ v = v) : stars G u f *ᵥ v = u • v := by
  have hh : stars G u f * same G = u • same G := by
    ext i j
    rw [stars_mul,same_idem h,smul_apply,smul_eq_mul]
    ring
  rw [← hv,mulVec_mulVec,hh,smul_mulVec_assoc]

theorem block_stars (h : 3 ≤ G.minDegree) :
    block G = stars G 1 (fun x => - weight G x) := by
  ext i j
  have hh := large h i.fst
  have hq : (0 : ℝ) < G.degree i.fst := by exact_mod_cast (show 0 < G.degree i.fst by omega)
  have he : (1 - - weight G i.fst) * (G.degree i.fst : ℝ)⁻¹ = weight G i.fst := by
    have hu : weight G i.fst * ((G.degree i.fst : ℝ) - 1) = 1 := by
      unfold weight
      rw [Nat.cast_sub (by omega),Nat.cast_one,inv_mul_cancel₀]
      have h3 : (3:ℝ) ≤ G.degree i.fst := by exact_mod_cast hh
      linarith
    rw [← div_eq_mul_inv,div_eq_iff hq.ne']
    linarith
  by_cases hj : i = j
  · subst j
    simp only [block,stars,same,of_apply,Matrix.one_apply,ne_eq,not_true_eq_false,
      false_and,if_false,if_true,mul_one,he,neg_add_cancel]
  · rw [sub_neg_eq_add] at he
    by_cases hf : j.fst = i.fst <;> simp [block,stars,same,hj,Ne.symm hj,Matrix.one_apply,hf,he]

def rootC (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  Real.sqrt ((1 - 2*weight G x)/3)

def rootD (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  Real.sqrt ((1 - rootC G x ^ 2)/3)

omit [DecidableEq V] in
theorem rootC_sq (h : 3 ≤ G.minDegree) (x : V) :
    rootC G x * rootC G x = (1-2*weight G x)/3 := by
  rw [rootC,← sq,Real.sq_sqrt]
  linarith [(weight_bounds h x).1]

omit [DecidableEq V] in
theorem rootD_sq (h : 3 ≤ G.minDegree) (x : V) :
    rootD G x * rootD G x = (1-rootC G x * rootC G x)/3 := by
  rw [rootD,← sq,Real.sq_sqrt, sq]
  rw [sq,rootC_sq h]
  linarith [weight_pos G x]

def model (h : 3 ≤ G.minDegree) : Model (transition G) where
  J := flip G
  B := block G
  C := stars G 1 (rootC G)
  D := stars G 0 (rootD G)
  symJ := flip_symm G
  symC := stars_symm G _ _
  symD := stars_symm G _ _
  jj := flip_sq G
  jb := flip_block G
  cc := by
    rw [stars_product h,block_stars h]
    ext i j
    simp only [stars,of_apply,rootC_sq h,add_apply,smul_apply,smul_eq_mul]
    ring
  dd := by
    rw [stars_product h,stars_product h]
    ext i j
    simp only [stars,of_apply,rootD_sq h,sub_apply,smul_apply,smul_eq_mul]
    ring

end
end Erdos64.Tree
