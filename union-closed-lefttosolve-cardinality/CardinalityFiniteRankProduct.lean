import CardinalityRationalRankCovariance

namespace UnionClosedBoundary
open Finset

def ratChainSum {α : Type*} (R : Finset α) (c f : α→ℚ) : ℚ := ∑ a∈R,c a*f a

/-- Weighted Chebyshev inequality on any finite set of ordered ranks. -/
theorem rat_chain_covariance {α : Type*} [LinearOrder α]
    (R : Finset α) (c f g : α→ℚ)
    (c0 : ∀ a∈R,0≤c a)
    (fm : ∀ a∈R,∀ b∈R,a≤b→f a≤f b)
    (gm : ∀ a∈R,∀ b∈R,a≤b→g a≤g b) :
    (ratChainSum R c f)*(ratChainSum R c g) ≤
      (∑ a∈R,c a)*ratChainSum R c (fun a => f a*g a) := by
  classical
  let C := ∑ a∈R,c a
  let W := ratChainSum R c (fun a => f a*g a)
  let F := ratChainSum R c f
  let G := ratChainSum R c g
  have mixed (h k : α→ℚ) :
      (∑ a∈R,∑ b∈R,c a*c b*h a*k b)=ratChainSum R c h*ratChainSum R c k := by
    unfold ratChainSum
    rw [sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    ring
  have diag : (∑ a∈R,∑ b∈R,c a*c b*f a*g a)=W*C := by
    unfold W C ratChainSum
    rw [sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    ring
  have diag' : (∑ a∈R,∑ b∈R,c a*c b*f b*g b)=W*C := by
    rw [sum_comm]
    calc
      _ = ∑ a∈R,∑ b∈R,c a*c b*f a*g a := by
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro b _
        ring
      _ = _ := diag
  have swap : (∑ a∈R,∑ b∈R,c a*c b*f b*g a)=G*F := by
    calc
      _ = ∑ a∈R,∑ b∈R,c a*c b*g a*f b := by
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro b _
        ring
      _ = _ := mixed g f
  have nn : 0≤∑ a∈R,∑ b∈R,c a*c b*((f a-f b)*(g a-g b)) := by
    apply sum_nonneg
    intro a ha
    apply sum_nonneg
    intro b hb
    apply mul_nonneg (mul_nonneg (c0 a ha) (c0 b hb))
    rcases le_total a b with ab|ba
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (fm a ha b hb ab))
        (sub_nonpos.mpr (gm a ha b hb ab))
    · exact mul_nonneg (sub_nonneg.mpr (fm b hb a ha ba)) (sub_nonneg.mpr (gm b hb a ha ba))
  have e :
      (∑ a∈R,∑ b∈R,c a*c b*((f a-f b)*(g a-g b))) =
        W*C+W*C-F*G-G*F := by
    calc
      _ = ∑ a∈R,∑ b∈R,(c a*c b*f a*g a+c a*c b*f b*g b-c a*c b*f a*g b-c a*c b*f b*g a) := by
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro b _
        ring
      _ = _ := by
        simp only [sum_add_distrib,sum_sub_distrib,diag,diag',swap,mixed]
        rfl
  rw [e] at nn
  change F*G≤C*W
  rw [mul_comm C W]
  rw [mul_comm G F] at nn
  have h : (2:ℚ)*(F*G)≤(2:ℚ)*(W*C) := by
    apply sub_nonneg.mp
    convert nn using 1; ring
  exact le_of_mul_le_mul_left h (by decide)

/-- A finite chain together with an arbitrary reference mass on its ranks. -/
abbrev RatRankFactor := Σ n : ℕ, Fin n→ℚ

def RatRankGrid : List RatRankFactor→Type
  | [] => Unit
  | a::s => Fin a.1 × RatRankGrid s

def ratGridLe : (s : List RatRankFactor)→RatRankGrid s→RatRankGrid s→Prop
  | [], _, _ => True
  | _::s, x, y => x.1≤y.1 ∧ ratGridLe s x.2 y.2

def ratGridSum : (s : List RatRankFactor)→(RatRankGrid s→ℚ)→ℚ
  | [], f => f ()
  | a::s, f => ∑ x : Fin a.1,a.2 x*ratGridSum s (fun y => f (x,y))

def ratGridMass (s : List RatRankFactor) : ℚ := ratGridSum s (fun _ => 1)

def ratGridMonotone (s : List RatRankFactor) (f : RatRankGrid s→ℚ) : Prop :=
  ∀ x y,ratGridLe s x y→f x≤f y

def ratGridNonnegative (s : List RatRankFactor) : Prop :=
  ∀ a∈s,∀ i : Fin a.1,0≤a.2 i

theorem rat_grid_le_refl (s : List RatRankFactor) (x : RatRankGrid s) : ratGridLe s x x := by
  induction s with
  | nil => trivial
  | cons a t ih => exact ⟨le_rfl,ih x.2⟩

theorem rat_grid_mass_cons (a : RatRankFactor) (s : List RatRankFactor) :
    ratGridMass (a::s)=(∑ x : Fin a.1,a.2 x)*ratGridMass s := by
  simp [ratGridMass,ratGridSum,sum_mul]

theorem rat_grid_sum_le (s : List RatRankFactor) (p : ratGridNonnegative s)
    (f g : RatRankGrid s→ℚ) (le : ∀ x,f x≤g x) :
    ratGridSum s f≤ratGridSum s g := by
  induction s with
  | nil => exact le ()
  | cons a t ih =>
    change (∑ x : Fin a.1,a.2 x*ratGridSum t (fun y => f (x,y)))≤
      ∑ x : Fin a.1,a.2 x*ratGridSum t (fun y => g (x,y))
    apply sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left (ih (fun b hb => p b (List.mem_cons_of_mem _ hb))
      _ _ (fun y => le (x,y))) (p a (List.mem_cons_self) x)

theorem rat_grid_sum_zero (s : List RatRankFactor) :
    ratGridSum s (fun _ => 0)=0 := by
  induction s with
  | nil => rfl
  | cons a t ih => simp [ratGridSum,ih]

theorem rat_grid_sum_mul (s : List RatRankFactor) (f : RatRankGrid s→ℚ) (a : ℚ) :
    ratGridSum s (fun x => a*f x)=a*ratGridSum s f := by
  induction s with
  | nil => rfl
  | cons d t ih =>
    simp only [ratGridSum]
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [ih]
    ring

theorem rat_grid_sum_nonneg (s : List RatRankFactor) (p : ratGridNonnegative s)
    (f : RatRankGrid s→ℚ) (h : ∀ x,0≤f x) : 0≤ratGridSum s f := by
  rw [←rat_grid_sum_zero s]
  exact rat_grid_sum_le s p _ _ h

/-- Product Chebyshev inequality for independent finite chains, with any
number of factors and no uniformity assumption on their masses. -/
theorem rat_grid_covariance (s : List RatRankFactor) (p : ratGridNonnegative s)
    (f g : RatRankGrid s→ℚ) (mf : ratGridMonotone s f) (mg : ratGridMonotone s g) :
    ratGridSum s f*ratGridSum s g≤ratGridMass s*ratGridSum s (fun x => f x*g x) := by
  induction s with
  | nil => simp [ratGridMass,ratGridSum]
  | cons a t ih =>
    let F (x : Fin a.1) := ratGridSum t (fun y => f (x,y))
    let G (x : Fin a.1) := ratGridSum t (fun y => g (x,y))
    let H (x : Fin a.1) := ratGridSum t (fun y => f (x,y)*g (x,y))
    let d := ratGridMass t
    have pt : ratGridNonnegative t := fun b hb => p b (List.mem_cons_of_mem _ hb)
    have pa (x : Fin a.1) : 0≤a.2 x := p a List.mem_cons_self x
    have hF (x y : Fin a.1) (xy : x≤y) : F x≤F y :=
      rat_grid_sum_le t pt _ _ (fun z => mf (x,z) (y,z) ⟨xy,rat_grid_le_refl t z⟩)
    have hG (x y : Fin a.1) (xy : x≤y) : G x≤G y :=
      rat_grid_sum_le t pt _ _ (fun z => mg (x,z) (y,z) ⟨xy,rat_grid_le_refl t z⟩)
    have hFG (x : Fin a.1) : F x*G x≤d*H x :=
      ih pt _ _ (fun u v h => mf (x,u) (x,v) ⟨le_rfl,h⟩)
        (fun u v h => mg (x,u) (x,v) ⟨le_rfl,h⟩)
    have fkg := rat_chain_covariance (univ : Finset (Fin a.1)) a.2 F G
      (fun x _ => pa x) (fun x _ y _ => hF x y) (fun x _ y _ => hG x y)
    have z : ratChainSum univ a.2 (fun x => F x*G x)≤d*ratChainSum univ a.2 H := by
      unfold ratChainSum
      rw [mul_sum]
      apply sum_le_sum
      intro x _
      calc
        _ ≤ a.2 x*(d*H x) := mul_le_mul_of_nonneg_left (hFG x) (pa x)
        _ = _ := by ring
    rw [rat_grid_mass_cons]
    change ratChainSum univ a.2 F*ratChainSum univ a.2 G≤
      ((∑ x : Fin a.1,a.2 x)*d)*ratChainSum univ a.2 H
    rw [mul_assoc]
    exact fkg.trans (mul_le_mul_of_nonneg_left z (sum_nonneg (fun x _ => pa x)))

theorem rat_grid_score_nonnegative (s : List RatRankFactor) (p : ratGridNonnegative s)
    (m : 0<ratGridMass s) (f g : RatRankGrid s→ℚ)
    (mf : ratGridMonotone s f) (mg : ratGridMonotone s g)
    (hf : ∀ x,0≤f x) (hg : 0≤ratGridSum s g) :
    0≤ratGridSum s (fun x => f x*g x) :=
  nonneg_of_mul_nonneg_right
    ((mul_nonneg (rat_grid_sum_nonneg s p f hf) hg).trans (rat_grid_covariance s p f g mf mg)) m

#print axioms rat_grid_covariance
#print axioms rat_grid_score_nonnegative
end UnionClosedBoundary
