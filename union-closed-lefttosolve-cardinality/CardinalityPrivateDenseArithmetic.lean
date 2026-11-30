import CardinalityPrivateCliqueArithmetic

namespace UnionClosedBoundary
open Finset

def privateDenseCutoff (n : ℕ) : ℕ := 2*(n/3)

def privateDenseOrdinary (n p s : ℕ) : ℤ := (p:ℤ)-2*cliquePrivateMissing n s

def privateDenseWeighted (n p s : ℕ) : ℤ :=
  4*((p:ℤ)+1+n)*privateDenseOrdinary n p s-(4*(p:ℤ)+(n:ℤ)^2)

private theorem private_dense_mass_full (n : ℕ) :
    (∑ s∈range (n+1),cliqueRankMass n s)=(3:ℤ)^n := by
  simpa only [cliqueRankMass,one_pow,one_mul,show (1:ℤ)+2=3 by decide] using
    (add_pow (1:ℤ) 2 n).symm

private theorem private_dense_tail_exponential (m : ℕ) (hm : 16≤m) :
    1600*(16:ℤ)^m≤(27:ℤ)^m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.add_succ,pow_succ,pow_succ]
    have base : 0≤(16:ℤ)^(16+k) := by positivity
    linarith only [ih,base]

private theorem private_dense_tail (n : ℕ) (hn : 48≤n) :
    100*(∑ s∈(range (n+1)).filter (fun s => privateDenseCutoff n≤s),cliqueRankMass n s)≤(3:ℤ)^n := by
  let m := n/3
  let R := (range (n+1)).filter (fun s => privateDenseCutoff n≤s)
  have point : ∀ s∈R,cliqueRankMass n s≤(2:ℤ)^(n-2*m)*(n.choose s:ℤ) := by
    intro s sr
    have z : 2*m≤s := (mem_filter.mp sr).2
    unfold cliqueRankMass
    apply Int.mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
    exact pow_le_pow_right₀ (by decide) (by omega)
  have sub : (∑ s∈R,(n.choose s:ℤ))≤∑ s∈range (n+1),(n.choose s:ℤ) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun s _ _ => Int.natCast_nonneg _)
  have target : (∑ s∈range (n+1),(n.choose s:ℤ))=(2:ℤ)^n := by
    simpa only [one_pow,one_mul,show (1:ℤ)+1=2 by decide] using (add_pow (1:ℤ) 1 n).symm
  have tail : (∑ s∈R,cliqueRankMass n s)≤(2:ℤ)^(n-2*m+n) := by
    calc
      _ ≤ ∑ s∈R,(2:ℤ)^(n-2*m)*(n.choose s:ℤ) := sum_le_sum point
      _ = (2:ℤ)^(n-2*m)*(∑ s∈R,(n.choose s:ℤ)) := by rw [mul_sum]
      _ ≤ (2:ℤ)^(n-2*m)*(2:ℤ)^n := by
        apply Int.mul_le_mul_of_nonneg_left _ (by positivity)
        rwa [←target]
      _ = _ := by rw [pow_add]
  have ex : n-2*m+n≤4*m+4 := by dsimp [m]; omega
  have q := (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) ex)
  rw [pow_add (2:ℤ) (4*m) 4,pow_mul,show (2:ℤ)^4=16 by decide] at q
  have k : 100*(∑ s∈R,cliqueRankMass n s)≤1600*(16:ℤ)^m := by linarith only [tail,q]
  have f := private_dense_tail_exponential m (by dsimp [m]; omega)
  have g : (27:ℤ)^m≤(3:ℤ)^n := by
    rw [show (27:ℤ)=3^3 by decide,←pow_mul]
    exact pow_le_pow_right₀ (by decide) (by dsimp [m]; omega)
  exact k.trans (f.trans g)

private theorem private_dense_missing_full (n : ℕ) (hn : 2≤n) :
    (∑ s∈range (n+1),cliqueRankMass n s*cliquePrivateMissing n s)=
      4*(n.choose 2:ℤ)*(3:ℤ)^(n-2) := by
  let f (s : ℕ) := cliqueRankMass n s*cliquePrivateMissing n s
  have step := sum_range_succ f (n-1)
  rw [show n-1+1=n by omega] at step
  change (∑ s∈range (n+1),f s)=_
  rw [sum_range_succ,step]
  have zero₁ : f n=0 := by simp [f,cliquePrivateMissing]
  have zero₂ : f (n-1)=0 := by simp [f,cliquePrivateMissing,show n-(n-1)=1 by omega]
  rw [zero₁,zero₂,add_zero,add_zero]
  exact clique_missing_moment n hn

private theorem private_dense_ref_lower (n p : ℕ) (hn : 48≤n)
    (dense : 19*n.choose 2≤20*p) (pMax : p≤n.choose 2) :
    (n.choose 2:ℤ)*(3:ℤ)^n≤
      25*(∑ s∈range (privateDenseCutoff n),cliqueRankMass n s*privateDenseOrdinary n p s) := by
  let C : ℤ := n.choose 2
  let P : ℤ := p
  let M := (3:ℤ)^n
  let W (s : ℕ) := cliqueRankMass n s
  let w (s : ℕ) := privateDenseOrdinary n p s
  let L := range (privateDenseCutoff n)
  let R := (range (n+1)).filter (fun s => privateDenseCutoff n≤s)
  have cn : 0≤C := Int.natCast_nonneg _
  have dn : 19*C≤20*P := by dsimp [C,P]; exact_mod_cast dense
  have pm : P≤C := by dsimp [C,P]; exact_mod_cast pMax
  have full : (∑ s∈range (n+1),W s*w s) = P*M-8*C*(3:ℤ)^(n-2) := by
    unfold W w privateDenseOrdinary P M
    simp only [mul_sub]
    rw [sum_sub_distrib,←sum_mul,private_dense_mass_full]
    simp_rw [show ∀ s,cliqueRankMass n s*(2*cliquePrivateMissing n s)=
      2*(cliqueRankMass n s*cliquePrivateMissing n s) by intro; ring]
    rw [←mul_sum,private_dense_missing_full n (by omega)]
    unfold C
    ring
  have cut : (∑ s∈L,W s*w s)+(∑ s∈R,W s*w s)=∑ s∈range (n+1),W s*w s := by
    have eq : (range (n+1)).filter (fun s => ¬privateDenseCutoff n≤s)=L := by
      ext s
      simp only [L,mem_filter,mem_range,not_le]
      have cc : privateDenseCutoff n≤n+1 := by unfold privateDenseCutoff; omega
      omega
    rw [←eq,add_comm]
    exact sum_filter_add_sum_filter_not _ _ _
  have tail : (∑ s∈R,W s*w s)≤C*∑ s∈R,W s := by
    rw [mul_sum]
    apply sum_le_sum
    intro s _
    have bb : w s≤P := by
      unfold w P privateDenseOrdinary cliquePrivateMissing
      have z : 0≤((n-s).choose 2:ℤ) := Int.natCast_nonneg _
      omega
    have nn : 0≤W s := by unfold W cliqueRankMass; positivity
    simpa only [mul_comm] using Int.mul_le_mul_of_nonneg_left (bb.trans pm) nn
  have mt : 100*(∑ s∈R,W s)≤M := private_dense_tail n hn
  have e : M=9*(3:ℤ)^(n-2) := by
    unfold M
    conv_lhs => rw [show n=(n-2)+2 by omega,pow_add]
    rw [show (3:ℤ)^2=9 by decide,mul_comm]
  have mp : 0≤M := by unfold M; positivity
  have prod := Int.mul_le_mul_of_nonneg_left mt cn
  have dens := Int.mul_le_mul_of_nonneg_right dn mp
  have bc := Int.mul_nonneg cn mp
  change C*M≤25*(∑ s∈L,W s*w s)
  nlinarith only [full,cut,tail,prod,dens,bc,congrArg (fun z => C*z) e]

theorem private_dense_reference_ordinary (n p : ℕ) (hn : 48≤n)
    (dense : 19*n.choose 2≤20*p) (pMax : p≤n.choose 2) :
    0≤∑ s∈range (privateDenseCutoff n),cliqueRankMass n s*privateDenseOrdinary n p s := by
  have d := private_dense_ref_lower n p hn dense pMax
  have p : 0≤(n.choose 2:ℤ)*(3:ℤ)^n := by positivity
  omega

private theorem private_dense_c_choose_bounds (n : ℕ) :
    ((n:ℤ)*((n:ℤ)-1)-1≤2*(n.choose 2:ℤ)) ∧ (2*(n.choose 2:ℤ)≤(n:ℤ)^2) := by
  by_cases h : 0<n
  · have z : ((n-1:ℕ):ℤ)=(n:ℤ)-1 := by omega
    have l : n*(n-1)≤2*n.choose 2+1 := by
      rw [Nat.choose_two_right]
      have eq := Nat.mod_add_div (n*(n-1)) 2
      have rem := Nat.mod_lt (n*(n-1)) (by decide : 0<2)
      omega
    have u : 2*n.choose 2≤n*n := by
      rw [Nat.choose_two_right]
      exact (Nat.mul_div_le (n*(n-1)) 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have li : (n:ℤ)*((n-1:ℕ):ℤ)≤2*(n.choose 2:ℤ)+1 := by exact_mod_cast l
    have ui : 2*(n.choose 2:ℤ)≤(n:ℤ)*(n:ℤ) := by exact_mod_cast u
    rw [z] at li
    constructor
    · omega
    · simpa only [pow_two] using ui
  · have eq : n=0 := by omega
    subst n
    decide

private theorem private_dense_high_product (n p : ℕ) (hn : 48≤n)
    (dense : 19*n.choose 2≤20*p) : (10*(n:ℤ)≤(p:ℤ)) ∧ ((n:ℤ)^2≤3*(p:ℤ)) := by
  have z : (48:ℤ)≤n := by exact_mod_cast hn
  have d : 19*(n.choose 2:ℤ)≤20*(p:ℤ) := by exact_mod_cast dense
  have c := (private_dense_c_choose_bounds n).1
  have t := Int.mul_nonneg (show 0≤(n:ℤ)-48 by omega) (Int.natCast_nonneg n)
  constructor <;> nlinarith only [z,d,c,t]

theorem private_dense_ordinary_high (n p s : ℕ) (hn : 48≤n)
    (dense : 19*n.choose 2≤20*p) (sHigh : privateDenseCutoff n≤s) :
    0<privateDenseOrdinary n p s := by
  have h : 2*(n-s)≤n := by unfold privateDenseCutoff at sHigh; omega
  have hi : 2*((n-s:ℕ):ℤ)≤(n:ℤ) := by exact_mod_cast h
  have nn : 0≤2*((n-s:ℕ):ℤ) := by positivity
  have sq := mul_self_le_mul_self nn hi
  have m := (private_dense_c_choose_bounds (n-s)).2
  have ⟨large,big⟩ := private_dense_high_product n p hn dense
  have p0 : (0:ℤ)<p := by
    have nz : (48:ℤ)≤n := by exact_mod_cast hn
    omega
  unfold privateDenseOrdinary cliquePrivateMissing
  nlinarith only [sq,m,big,p0]

theorem private_dense_ordinary_mono (n p : ℕ) : Monotone (privateDenseOrdinary n p) := by
  intro s t le
  have m := Nat.choose_le_choose 2 (Nat.sub_le_sub_left le n)
  have k : ((n-t).choose 2:ℤ)≤((n-s).choose 2:ℤ) := by exact_mod_cast m
  unfold privateDenseOrdinary cliquePrivateMissing
  omega

theorem private_dense_weighted_mono (n p : ℕ) : Monotone (privateDenseWeighted n p) := by
  intro s t le
  unfold privateDenseWeighted
  exact sub_le_sub_right (Int.mul_le_mul_of_nonneg_left (private_dense_ordinary_mono n p le)
    (by positivity)) _

theorem private_dense_reference_weighted (n p : ℕ) (hn : 48≤n)
    (dense : 19*n.choose 2≤20*p) (pMax : p≤n.choose 2) :
    0≤∑ s∈range (privateDenseCutoff n),cliqueRankMass n s*privateDenseWeighted n p s := by
  let L := range (privateDenseCutoff n)
  let P : ℤ := p
  let C : ℤ := n.choose 2
  let N : ℤ := n
  let M := (3:ℤ)^n
  let a := 4*(P+1+N)
  let b := 4*P+N^2
  let O := ∑ s∈L,cliqueRankMass n s*privateDenseOrdinary n p s
  let Z := ∑ s∈L,cliqueRankMass n s
  have cl : P≤C := by dsimp [P,C]; exact_mod_cast pMax
  have n0 : 0≤N := Int.natCast_nonneg _
  have p0 : 0≤P := Int.natCast_nonneg _
  have la : 10*N≤P := (private_dense_high_product n p hn dense).1
  have n48 : 48≤N := by dsimp [N]; exact_mod_cast hn
  have s1 := mul_self_le_mul_self (show 0≤10*N by omega) la
  have s2 := Int.mul_nonneg p0 (show 0≤P-100 by omega)
  have s3 := Int.mul_nonneg p0 (show 0≤N+1 by omega)
  have eq : 25*b≤a*C := by
    have k := Int.mul_le_mul_of_nonneg_left cl (show 0≤a by dsimp [a]; omega)
    dsimp only [a,b] at k ⊢
    nlinarith only [k,s1,s2,s3]
  have z : Z≤M := by
    unfold M Z
    rw [←private_dense_mass_full]
    apply sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr ?_) (fun s _ _ => by
      unfold cliqueRankMass
      positivity)
    unfold privateDenseCutoff
    omega
  have ref : C*M≤25*O := private_dense_ref_lower n p hn dense pMax
  have ta := Int.mul_le_mul_of_nonneg_left ref (show 0≤a by dsimp [a]; omega)
  have tb := Int.mul_le_mul_of_nonneg_left z (show 0≤b by dsimp [b]; positivity)
  have tc := Int.mul_le_mul_of_nonneg_right eq (show 0≤M by dsimp [M]; positivity)
  have pay : 0≤a*O-b*Z := by nlinarith only [ta,tb,tc]
  have lin : (∑ s∈L,cliqueRankMass n s*privateDenseWeighted n p s)=a*O-b*Z := by
    unfold O Z
    rw [mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro s _
    unfold privateDenseWeighted a b N P
    ring
  rw [←lin] at pay
  exact pay

#print axioms private_dense_ordinary_high
#print axioms private_dense_reference_weighted
#print axioms private_dense_reference_ordinary
end UnionClosedBoundary
