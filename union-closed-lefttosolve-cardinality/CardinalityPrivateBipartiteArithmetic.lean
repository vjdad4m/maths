import CardinalityPrivateCliqueArithmetic

namespace UnionClosedBoundary
open Finset

def bipPrivateMissing (a b s t : ℕ) : ℤ :=
  ((a-s:ℕ):ℤ)*((b-t:ℕ):ℤ)

def bipPrivateImbalance (a b s t : ℕ) : ℤ := (a:ℤ)*(b:ℤ)-2*bipPrivateMissing a b s t

/-- A monotone lower bound for eight times the intrinsic score, sufficient
for the product-rank comparison. -/
def bipAffineLower (a b s t : ℕ) : ℤ :=
  4*((a:ℤ)*(b:ℤ)+1+((a:ℤ)+(b:ℤ)))*bipPrivateImbalance a b s t -
    (4*((a:ℤ)*(b:ℤ))+((a:ℤ)+(b:ℤ))^2)

def bipReferenceSum (a b : ℕ) (w : ℕ→ℕ→ℤ) : ℤ :=
  ∑ s∈range a,∑ t∈range b,cliqueRankMass a s*cliqueRankMass b t*w s t

private theorem bip_side_mass (n : ℕ) :
    (∑ s∈range n,cliqueRankMass n s)=(3:ℤ)^n-1 := by
  have full : (∑ s∈range (n+1),cliqueRankMass n s)=(3:ℤ)^n := by
    simpa only [cliqueRankMass,one_pow,one_mul,show (1:ℤ)+2=3 by decide] using
      (add_pow (1:ℤ) 2 n).symm
  rw [sum_range_succ] at full
  have z : cliqueRankMass n n = 1 := by simp [cliqueRankMass]
  omega

private theorem bip_side_first_moment (n : ℕ) (pos : 0<n) :
    (∑ s∈range n,cliqueRankMass n s*((n-s:ℕ):ℤ))=2*(n:ℤ)*(3:ℤ)^(n-1) := by
  have past : (∑ s∈range n,cliqueRankMass (n-1) s)=(3:ℤ)^(n-1) := by
    have z := (add_pow (1:ℤ) 2 (n-1)).symm
    rw [show n-1+1=n by omega] at z
    simpa only [cliqueRankMass,one_pow,one_mul,show (1:ℤ)+2=3 by decide] using z
  calc
    _ = ∑ s∈range n,2*(n:ℤ)*cliqueRankMass (n-1) s := by
      apply sum_congr rfl
      intro s h
      have sr := mem_range.mp h
      have zd := Nat.choose_mul_succ_eq (n-1) s
      rw [show n-1+1=n by omega] at zd
      have zi := congrArg (fun x : ℕ => (x:ℤ)) zd
      simp only [Nat.cast_mul] at zi
      have eq : (2:ℤ)^(n-s)=(2:ℤ)^(n-1-s)*2 := by
        rw [show n-s=(n-1-s)+1 by omega,pow_succ]
      unfold cliqueRankMass
      rw [eq]
      calc
        _ = (2:ℤ)^(n-1-s)*2*((n.choose s:ℤ)*((n-s:ℕ):ℤ)) := by ring
        _ = _ := by rw [←zi]; ring
    _ = _ := by rw [←mul_sum,past]

private theorem bip_ref_product (a b : ℕ) (f g : ℕ→ℤ) :
    bipReferenceSum a b (fun s t => f s*g t)=
      (∑ s∈range a,cliqueRankMass a s*f s)*(∑ t∈range b,cliqueRankMass b t*g t) := by
  unfold bipReferenceSum
  rw [sum_mul]
  apply sum_congr rfl
  intro s _
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  ring

private theorem bip_reference_imbalance_formula (a b : ℕ) (pa : 0<a) (pb : 0<b) :
    bipReferenceSum a b (bipPrivateImbalance a b)=
      (a:ℤ)*(b:ℤ)*(((3:ℤ)^a-1)*((3:ℤ)^b-1))-
        8*(a:ℤ)*(b:ℤ)*(3:ℤ)^(a-1)*(3:ℤ)^(b-1) := by
  let P : ℤ := (a:ℤ)*(b:ℤ)
  have fact :
      bipReferenceSum a b (bipPrivateImbalance a b)=
        P*bipReferenceSum a b (fun _ _ => 1)-2*bipReferenceSum a b
          (fun s t => ((a-s:ℕ):ℤ)*((b-t:ℕ):ℤ)) := by
    unfold bipReferenceSum
    rw [mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro s _
    rw [mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    unfold bipPrivateImbalance bipPrivateMissing P
    ring
  rw [fact,show (fun _ _ : ℕ => (1:ℤ))=(fun _ _ => (1:ℤ)*1) by funext s t; simp,
    bip_ref_product a b (fun _ => 1) (fun _ => 1)]
  simp only [mul_one,bip_side_mass]
  rw [bip_ref_product a b (fun s => ((a-s:ℕ):ℤ)) (fun t => ((b-t:ℕ):ℤ)),
    bip_side_first_moment a pa,bip_side_first_moment b pb]
  unfold P
  ring

private theorem bip_at_least_twenty_seven (n : ℕ) (large : 4≤n) :
    (27:ℤ)≤(3:ℤ)^(n-1) := by
  have old : (3:ℕ)^3≤(3:ℕ)^(n-1) := Nat.pow_le_pow_right (by decide : 0<3) (by omega)
  have h : (27:ℤ)≤(3:ℤ)^(n-1) := by exact_mod_cast old
  exact h

theorem bip_reference_imbalance_at_least_twelfth (a b : ℕ) (ha : 4≤a) (hb : 4≤b) :
    (a:ℤ)*(b:ℤ)*(((3:ℤ)^a-1)*((3:ℤ)^b-1))≤
      12*bipReferenceSum a b (bipPrivateImbalance a b) := by
  let A := (3:ℤ)^(a-1)
  let B := (3:ℤ)^(b-1)
  let P : ℤ := (a:ℤ)*(b:ℤ)
  have ah : (27:ℤ)≤A := bip_at_least_twenty_seven a ha
  have bh : (27:ℤ)≤B := bip_at_least_twenty_seven b hb
  have ap : (3:ℤ)^a=3*A := by unfold A; rw [←pow_succ']; congr 1; omega
  have bp : (3:ℤ)^b=3*B := by unfold B; rw [←pow_succ']; congr 1; omega
  have c := mul_le_mul (show (16:ℤ)≤A-11 by omega) (show (16:ℤ)≤B-11 by omega)
    (by decide : (0:ℤ)≤16) (show 0≤A-11 by omega)
  have e : 96*A*B≤11*((3*A-1)*(3*B-1)) := by nlinarith
  have m := Int.mul_le_mul_of_nonneg_left e (show 0≤P by unfold P; positivity)
  rw [bip_reference_imbalance_formula a b (by omega) (by omega),ap,bp]
  dsimp only [P,A,B] at m ⊢
  nlinarith only [m]

private theorem bip_large_product_budget (a b : ℕ) (ha : 4≤a) (hb : 4≤b) :
    12*(4*((a:ℤ)*(b:ℤ))+((a:ℤ)+(b:ℤ))^2) ≤
      4*((a:ℤ)*(b:ℤ)+1+((a:ℤ)+(b:ℤ)))*((a:ℤ)*(b:ℤ)) := by
  let P : ℤ := (a:ℤ)*(b:ℤ)
  let n : ℤ := (a:ℤ)+(b:ℤ)
  have az : (4:ℤ)≤(a:ℤ) := by exact_mod_cast ha
  have bz : (4:ℤ)≤(b:ℤ) := by exact_mod_cast hb
  have ap := Int.mul_le_mul_of_nonneg_right az (Int.natCast_nonneg b)
  have bp := Int.mul_le_mul_of_nonneg_right bz (Int.natCast_nonneg a)
  have size : 2*n≤P := by unfold n P; nlinarith
  have t : 16≤P := mul_le_mul az bz (by decide) (Int.natCast_nonneg _)
  have nonneg : 0≤P := by omega
  have tight := Int.mul_le_mul_of_nonneg_right size (show 0≤n by unfold n; positivity)
  have wide := Int.mul_le_mul_of_nonneg_right size nonneg
  have extra := Int.mul_nonneg nonneg (show 0≤P-16 by omega)
  change 12*(4*P+n^2)≤4*(P+1+n)*P
  nlinarith only [tight,wide,extra,nonneg]

private theorem bip_reference_mass (a b : ℕ) :
    bipReferenceSum a b (fun _ _ => 1)=((3:ℤ)^a-1)*((3:ℤ)^b-1) := by
  rw [show (fun _ _ : ℕ => (1:ℤ))=(fun _ _ => (1:ℤ)*1) by funext s t; simp,
    bip_ref_product a b (fun _ => 1) (fun _ => 1)]
  simp only [mul_one,bip_side_mass]

theorem bip_ordinary_baseline (a b : ℕ) (ha : 4≤a) (hb : 4≤b) :
    0≤bipReferenceSum a b (bipPrivateImbalance a b) := by
  have each (n : ℕ) : 0≤(3:ℤ)^n-1 := by
    exact sub_nonneg.mpr (one_le_pow₀ (by decide : (1:ℤ)≤3))
  have p : 0≤(a:ℤ)*(b:ℤ)*(((3:ℤ)^a-1)*((3:ℤ)^b-1)) :=
    mul_nonneg (by positivity) (mul_nonneg (each a) (each b))
  have k := bip_reference_imbalance_at_least_twelfth a b (by omega) (by omega)
  omega

theorem bip_weighted_baseline (a b : ℕ) (ha : 4≤a) (hb : 4≤b) :
    0≤bipReferenceSum a b (bipAffineLower a b) := by
  let P : ℤ := (a:ℤ)*(b:ℤ)
  let n : ℤ := (a:ℤ)+(b:ℤ)
  let M := ((3:ℤ)^a-1)*((3:ℤ)^b-1)
  let D := bipReferenceSum a b (bipPrivateImbalance a b)
  have dist :
      bipReferenceSum a b (bipAffineLower a b) =
        4*(P+1+n)*D-(4*P+n^2)*bipReferenceSum a b (fun _ _ => 1) := by
    unfold D
    unfold bipReferenceSum
    rw [mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro s _
    rw [mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    unfold bipAffineLower P n
    ring
  have each (z : ℕ) : 0≤(3:ℤ)^z-1 :=
    sub_nonneg.mpr (one_le_pow₀ (by decide : (1:ℤ)≤3))
  have m0 : 0≤M := mul_nonneg (each a) (each b)
  have d : P*M≤12*D := bip_reference_imbalance_at_least_twelfth a b (by omega) (by omega)
  have c : 12*(4*P+n^2)≤4*(P+1+n)*P := bip_large_product_budget a b ha hb
  have e := Int.mul_le_mul_of_nonneg_right c m0
  have g := Int.mul_le_mul_of_nonneg_left d (show 0≤4*(P+1+n) by unfold P n; positivity)
  rw [dist,bip_reference_mass]
  change 0≤4*(P+1+n)*D-(4*P+n^2)*M
  nlinarith

/-- Center the gate count at half its full range before completing
the square. This reduces the uniform quadratic loss by a factor of four. -/
theorem private_score_affine_bound (P h g n : ℤ) (gn : g≤n) (g0 : 0≤g) :
    let D := 2*h-P
    4*(P+1+n)*D-4*P-n^2≤8*(D*(h+g)-(P-h)) := by
  let D := 2*h-P
  have e : D=2*h-P := rfl
  have s₀ := sq_nonneg (2*D+2*g-n)
  have s₁ := Int.mul_nonneg g0 (show 0≤n-g by omega)
  change 4*(P+1+n)*D-4*P-n^2≤8*(D*(h+g)-(P-h))
  have eq : 8*(D*(h+g)-(P-h))-(4*(P+1+n)*D-4*P-n^2) =
      (2*D+2*g-n)^2+4*g*(n-g) := by
    rw [e]
    ring
  linarith only [eq,s₀,s₁]

#print axioms bip_ordinary_baseline
#print axioms bip_weighted_baseline
#print axioms private_score_affine_bound
end UnionClosedBoundary
