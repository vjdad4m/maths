import CardinalityBooleanRankAssociation
import CardinalityPrivateMultipartiteGeometry
import CardinalityPrivateBipartiteArithmetic

namespace UnionClosedBoundary
open Finset

/-- Mass per subset when the status of a part as fully selected or
not fully selected has been fixed. Unselected vertices have weight 2. -/
def multiRankMass (m : ℕ) (active : Bool) (r : ℕ) : ℚ :=
  if (decide (r<m))=active then (2:ℚ)^(m-r) else 0

theorem multi_rank_mass_nonneg (m : ℕ) (a : Bool) (r : ℕ) : 0≤multiRankMass m a r := by
  unfold multiRankMass
  split <;> positivity

abbrev MultiChoice {k : ℕ} (size : Fin k→ℕ) := ∀ i,Finset (Fin (size i))

def multiChoiceMass {k : ℕ} (size : Fin k→ℕ) (active : Finset (Fin k))
    (i : Fin k) (A : Finset (Fin (size i))) : ℚ :=
  multiRankMass (size i) (decide (i∈active)) A.card

private theorem multi_full_choice_mass (m : ℕ) (A : Finset (Fin m)) :
    multiRankMass m false A.card=if A=univ then 1 else 0 := by
  by_cases h : A=univ
  · subst A
    simp [multiRankMass]
  · have i : A ⊂ (univ:Finset (Fin m)) := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,h⟩
    have l : A.card<m := by simpa using card_lt_card i
    simp [multiRankMass,l,h]

theorem multi_factor_mass (m : ℕ) (active : Bool) :
    (∑ A : Finset (Fin m),multiRankMass m active A.card)=
      if active then (3:ℚ)^m-1 else 1 := by
  classical
  cases active
  · simp only [Bool.false_eq_true, if_false, multi_full_choice_mass]
    simp
  · rw [if_pos rfl,rank_bool_sum]
    let f (r : ℕ) := (↑(cliqueRankMass m r):ℚ)
    have e : (∑ r∈range (m+1),∑ A∈(univ:Finset (Fin m)).powersetCard r,
        multiRankMass m true A.card)=∑ r∈range (m+1),if r<m then f r else 0 := by
      apply sum_congr rfl
      intro r _
      have g : (∑ A∈(univ:Finset (Fin m)).powersetCard r,multiRankMass m true A.card)=
          ∑ _A∈(univ:Finset (Fin m)).powersetCard r,multiRankMass m true r :=
        sum_congr rfl (fun A ha => by rw [(mem_powersetCard.mp ha).2])
      rw [g,sum_const,nsmul_eq_mul]
      by_cases h : r<m
      · simp [multiRankMass,h,f,cliqueRankMass,card_powersetCard,mul_comm]
      · simp [multiRankMass,h]
    rw [e,sum_range_succ]
    simp only [lt_irrefl,if_false,add_zero]
    have q : (∑ r∈range m, if r<m then f r else 0)=∑ r∈range m,f r :=
      sum_congr rfl (fun r rR => if_pos (mem_range.mp rR))
    rw [q]
    dsimp only [f]
    exact_mod_cast bip_side_mass m

theorem multi_factor_first_moment (m : ℕ) (active : Bool) (hm : 0<m) :
    (∑ A : Finset (Fin m),multiRankMass m active A.card*((m-A.card:ℕ):ℚ))=
      if active then 2*(m:ℚ)*(3:ℚ)^(m-1) else 0 := by
  classical
  cases active
  · simp [multi_full_choice_mass,ite_mul]
  · rw [if_pos rfl,rank_bool_sum]
    let f (r : ℕ) := (↑(cliqueRankMass m r):ℚ)*((m-r:ℕ):ℚ)
    have e : (∑ r∈range (m+1),∑ A∈(univ:Finset (Fin m)).powersetCard r,
        multiRankMass m true A.card*((m-A.card:ℕ):ℚ))=∑ r∈range (m+1),if r<m then f r else 0 := by
      apply sum_congr rfl
      intro r _
      have g : (∑ A∈(univ:Finset (Fin m)).powersetCard r,
          multiRankMass m true A.card*((m-A.card:ℕ):ℚ))=
          ∑ _A∈(univ:Finset (Fin m)).powersetCard r,multiRankMass m true r*((m-r:ℕ):ℚ) :=
        sum_congr rfl (fun A ha => by rw [(mem_powersetCard.mp ha).2])
      rw [g,sum_const,nsmul_eq_mul]
      by_cases h : r<m
      · simp only [multiRankMass,h,decide_true,if_true,f,cliqueRankMass,card_powersetCard,
          card_univ,Fintype.card_fin,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast]
        ring
      · simp [multiRankMass,h]
    rw [e,sum_range_succ]
    simp only [lt_irrefl,if_false,add_zero]
    have q : (∑ r∈range m, if r<m then f r else 0)=∑ r∈range m,f r :=
      sum_congr rfl (fun r rR => if_pos (mem_range.mp rR))
    rw [q]
    dsimp only [f]
    exact_mod_cast bip_side_first_moment m hm

theorem multi_factor_missing_bound (m : ℕ) (active : Bool) (hm : 4≤m) :
    (∑ A : Finset (Fin m),multiRankMass m active A.card*((m-A.card:ℕ):ℚ))≤
      (27/40:ℚ)*(m:ℚ)*(∑ A : Finset (Fin m),multiRankMass m active A.card) := by
  rw [multi_factor_mass,multi_factor_first_moment m active (by omega)]
  cases active
  · simp; positivity
  · simp only [if_true]
    let T := (3:ℚ)^(m-1)
    have h : (27:ℚ)≤T := by
      unfold T
      have e : (3:ℚ)^3≤(3:ℚ)^(m-1) := pow_le_pow_right₀ (by decide) (by omega)
      norm_num at e
      exact e
    have eq : (3:ℚ)^m=3*T := by
      unfold T
      rw [←pow_succ',show m-1+1=m by omega]
    rw [eq]
    have e : (2:ℚ)*T≤(27/40:ℚ)*(3*T-1) := by linarith
    have p := mul_le_mul_of_nonneg_left e (show (0:ℚ)≤m by positivity)
    nlinarith only [p]

def multiChoiceOrdinary {k : ℕ} (size : Fin k→ℕ) (A : MultiChoice size) : ℤ :=
  (Fintype.card (MultiEdge size):ℤ)-
    2*∑ p : MultiPartPair k,((size p.val.1-(A p.val.1).card:ℕ):ℤ)*
      ((size p.val.2-(A p.val.2).card:ℕ):ℤ)

def multiChoiceWeighted {k : ℕ} (size : Fin k→ℕ) (A : MultiChoice size) : ℤ :=
  4*((Fintype.card (MultiEdge size):ℤ)+1+Fintype.card (MultiVertex size))*multiChoiceOrdinary size A -
    (4*(Fintype.card (MultiEdge size):ℤ)+(Fintype.card (MultiVertex size):ℤ)^2)

theorem multi_choice_ordinary_eq {k : ℕ} (size : Fin k→ℕ) (A : MultiChoice size) :
    multiChoiceOrdinary size A=privateEdgeImbalance multiEndpoints (multi_selection A) := by
  have h := multi_missing_count A
  have t : (privateEdgeTouched multiEndpoints (multi_selection A)).card≤Fintype.card (MultiEdge size) := by
    simpa using card_le_card (subset_univ (privateEdgeTouched multiEndpoints (multi_selection A)))
  have e := Nat.sub_add_cancel t
  rw [h] at e
  have cast : ((∑ p : MultiPartPair k,(size p.val.1-(A p.val.1).card)*(size p.val.2-(A p.val.2).card):ℕ):ℤ) +
      (privateEdgeTouched multiEndpoints (multi_selection A)).card=Fintype.card (MultiEdge size) := by
    exact_mod_cast e
  push_cast at cast
  unfold multiChoiceOrdinary privateEdgeImbalance
  omega

theorem multi_choice_ordinary_mono {k : ℕ} (size : Fin k→ℕ) (A B : MultiChoice size)
    (m : ∀ i,(A i).card≤(B i).card) : multiChoiceOrdinary size A≤multiChoiceOrdinary size B := by
  unfold multiChoiceOrdinary
  apply sub_le_sub_left
  apply Int.mul_le_mul_of_nonneg_left _ (by decide)
  apply sum_le_sum
  intro p _
  apply mul_le_mul
  · exact_mod_cast Nat.sub_le_sub_left (m p.val.1) (size p.val.1)
  · exact_mod_cast Nat.sub_le_sub_left (m p.val.2) (size p.val.2)
  · positivity
  · positivity

theorem multi_choice_weighted_mono {k : ℕ} (size : Fin k→ℕ) (A B : MultiChoice size)
    (m : ∀ i,(A i).card≤(B i).card) : multiChoiceWeighted size A≤multiChoiceWeighted size B := by
  unfold multiChoiceWeighted
  exact sub_le_sub_right
    (Int.mul_le_mul_of_nonneg_left (multi_choice_ordinary_mono size A B m) (by positivity)) _

private theorem multi_pair_prod {k : ℕ} (x y : Fin k) (ne : x≠y)
    (h : Fin k→ℚ) : (∏ i,if i=x∨i=y then h i else 1)=h x*h y := by
  classical
  rw [prod_ite,prod_const_one,mul_one]
  have v : (univ:Finset (Fin k)).filter (fun i => i=x∨i=y)={x,y} := by ext i; simp
  rw [v,prod_insert (by simp [ne]),prod_singleton]

theorem multi_conditioned_mass_pos {k : ℕ} (size : Fin k→ℕ) (act : Finset (Fin k))
    (big : ∀ i,4≤size i) : 0<∏ i,∑ A : Finset (Fin (size i)),multiChoiceMass size act i A := by
  apply prod_pos
  intro i _
  rw [show (∑ A : Finset (Fin (size i)),multiChoiceMass size act i A)=
    ∑ A : Finset (Fin (size i)),multiRankMass (size i) (decide (i∈act)) A.card by rfl,multi_factor_mass]
  split
  · apply sub_pos.mpr
    exact one_lt_pow₀ (by decide) (by have := big i; omega)
  · decide

private theorem multi_pair_moment {k : ℕ} (size : Fin k→ℕ) (A : Finset (Fin k))
    (big : ∀ i,4≤size i) (p : MultiPartPair k) :
    ratPiSum (multiChoiceMass size A) (fun T =>
      ((size p.val.1-(T p.val.1).card:ℕ):ℚ)*((size p.val.2-(T p.val.2).card:ℕ):ℚ)) ≤
      (11/24:ℚ)*(size p.val.1:ℚ)*(size p.val.2:ℚ)*
      (∏ i,∑ T : Finset (Fin (size i)),multiChoiceMass size A i T) := by
  let c := multiChoiceMass size A
  let x := p.val.1
  let y := p.val.2
  have ne : x≠y := ne_of_lt p.property
  let h (i : Fin k) (T : Finset (Fin (size i))) : ℚ :=
    if i=x∨i=y then ((size i-T.card:ℕ):ℚ) else 1
  let upper (i : Fin k) : ℚ := if i=x∨i=y then (27/40:ℚ)*(size i:ℚ) else 1
  let M (i : Fin k) := ∑ T : Finset (Fin (size i)),c i T
  have h0 (i : Fin k) (T : Finset (Fin (size i))) : 0≤h i T := by dsimp [h]; split <;> positivity
  have c0 (i : Fin k) (T : Finset (Fin (size i))) : 0≤c i T :=
    multi_rank_mass_nonneg _ _ _
  have mom (i : Fin k) : (∑ T : Finset (Fin (size i)),c i T*h i T)≤upper i*M i := by
    by_cases ha : i=x∨i=y
    · simpa only [h,upper,M,c,multiChoiceMass,if_pos ha] using multi_factor_missing_bound (size i) (decide (i∈A)) (big i)
    · simp only [h,upper,M,if_neg ha,mul_one,one_mul,le_refl]
  have eq : (fun T : MultiChoice size =>
      ((size x-(T x).card:ℕ):ℚ)*((size y-(T y).card:ℕ):ℚ))=
        fun T => ∏ i,h i (T i) := by
    funext T
    simpa only [h] using (multi_pair_prod x y ne (fun i => ((size i-(T i).card:ℕ):ℚ))).symm
  change ratPiSum c (fun T => ((size x-(T x).card:ℕ):ℚ)*((size y-(T y).card:ℕ):ℚ)) ≤
    (11/24:ℚ)*(size x:ℚ)*(size y:ℚ)*(∏ i,M i)
  rw [eq,rat_pi_sum_prod]
  have ub := prod_le_prod (s:=(univ:Finset (Fin k)))
    (fun i _ => show 0≤∑ T : Finset (Fin (size i)),c i T*h i T from
      sum_nonneg (fun T _ => mul_nonneg (c0 i T) (h0 i T)))
    (fun i _ => mom i)
  refine ub.trans ?_
  rw [prod_mul_distrib,show (∏ i,upper i)=(27/40:ℚ)*(size x:ℚ)*((27/40:ℚ)*(size y:ℚ)) from
    multi_pair_prod x y ne _]
  have scale : (27/40:ℚ)*(size x:ℚ)*((27/40:ℚ)*(size y:ℚ))≤
      (11/24:ℚ)*(size x:ℚ)*(size y:ℚ) := by
    have m : 0≤(size x:ℚ)*(size y:ℚ) := by positivity
    nlinarith only [m]
  exact mul_le_mul_of_nonneg_right scale (prod_nonneg (fun i _ => sum_nonneg (fun T _ => c0 i T)))

private theorem multi_reference_lower {k : ℕ} (size : Fin k→ℕ) (A : Finset (Fin k))
    (big : ∀ i,4≤size i) :
    (Fintype.card (MultiEdge size):ℚ)*(∏ i,∑ T : Finset (Fin (size i)),multiChoiceMass size A i T) ≤
      12*ratPiSum (multiChoiceMass size A) (fun T => (multiChoiceOrdinary size T:ℚ)) := by
  let c := multiChoiceMass size A
  let M := ∏ i,∑ T : Finset (Fin (size i)),c i T
  let P : ℚ := Fintype.card (MultiEdge size)
  let missing (p : MultiPartPair k) (T : MultiChoice size) : ℚ :=
    ((size p.val.1-(T p.val.1).card:ℕ):ℚ)*((size p.val.2-(T p.val.2).card:ℕ):ℚ)
  have eq : (fun T : MultiChoice size => (multiChoiceOrdinary size T:ℚ)) =
      fun T => P*1-2*∑ p : MultiPartPair k,missing p T := by
    funext T
    unfold multiChoiceOrdinary missing P
    push_cast
    ring
  have h : (∑ p : MultiPartPair k,ratPiSum c (missing p))≤(11/24:ℚ)*P*M := by
    calc
      _ ≤ ∑ p : MultiPartPair k,(11/24:ℚ)*(size p.val.1:ℚ)*(size p.val.2:ℚ)*M :=
        sum_le_sum (fun p _ => multi_pair_moment size A big p)
      _ = _ := by
        unfold P
        rw [multi_edge_count,Nat.cast_sum,mul_sum,sum_mul]
        apply sum_congr rfl
        intro p _
        push_cast
        ring
  change P*M≤12*ratPiSum c (fun T => (multiChoiceOrdinary size T:ℚ))
  rw [eq,rat_pi_sum_sub,rat_pi_sum_mul,rat_pi_sum_mul,rat_pi_mass,rat_pi_sum_finset]
  change P*M≤12*(P*M-2*∑ p : MultiPartPair k,ratPiSum c (missing p))
  linarith only [h]

theorem multi_reference_ordinary {k : ℕ} (size : Fin k→ℕ) (A : Finset (Fin k))
    (big : ∀ i,4≤size i) :
    0≤ratPiSum (multiChoiceMass size A) (fun T => (multiChoiceOrdinary size T:ℚ)) := by
  have m := multi_conditioned_mass_pos size A big
  have e := multi_reference_lower size A big
  have p := mul_nonneg (show 0≤(Fintype.card (MultiEdge size):ℚ) by positivity) m.le
  linarith only [e,p]

theorem multi_reference_weighted {k : ℕ} (size : Fin k→ℕ) (A : Finset (Fin k))
    (big : ∀ i,4≤size i)
    (enough : 2*Fintype.card (MultiVertex size)≤Fintype.card (MultiEdge size))
    (edges : 16≤Fintype.card (MultiEdge size)) :
    0≤ratPiSum (multiChoiceMass size A) (fun T => (multiChoiceWeighted size T:ℚ)) := by
  let P : ℚ := Fintype.card (MultiEdge size)
  let N : ℚ := Fintype.card (MultiVertex size)
  let M := ∏ i,∑ T : Finset (Fin (size i)),multiChoiceMass size A i T
  let d := ratPiSum (multiChoiceMass size A) (fun T => (multiChoiceOrdinary size T:ℚ))
  have mass : 0<M := multi_conditioned_mass_pos size A big
  have e : P*M≤12*d := multi_reference_lower size A big
  have v : 2*N≤P := by dsimp [N,P]; exact_mod_cast enough
  have w : 16≤P := by dsimp [P]; exact_mod_cast edges
  have p0 : 0≤P := by linarith
  have n0 : 0≤N := Nat.cast_nonneg _
  have tight := mul_le_mul_of_nonneg_right v n0
  have wide := mul_le_mul_of_nonneg_right v p0
  have large := mul_nonneg p0 (show 0≤P-16 by linarith)
  have budget : 12*(4*P+N^2)≤4*(P+1+N)*P := by
    nlinarith only [tight,wide,large,p0]
  have b := mul_le_mul_of_nonneg_right budget mass.le
  have j := mul_le_mul_of_nonneg_left e (show 0≤4*(P+1+N) by linarith)
  have eq : (fun T : MultiChoice size => (multiChoiceWeighted size T:ℚ)) =
      fun T => 4*(P+1+N)*(multiChoiceOrdinary size T:ℚ)-(4*P+N^2)*1 := by
    funext T
    unfold multiChoiceWeighted P N
    push_cast
    ring
  rw [eq,rat_pi_sum_sub,rat_pi_sum_mul,rat_pi_sum_mul,rat_pi_mass]
  change 0≤4*(P+1+N)*d-(4*P+N^2)*M
  nlinarith only [b,j]

#print axioms multi_reference_ordinary
#print axioms multi_reference_weighted
#print axioms multi_choice_ordinary_eq
#print axioms multi_choice_weighted_mono
#print axioms multi_pair_moment
#print axioms multi_factor_mass
#print axioms multi_factor_first_moment
#print axioms multi_factor_missing_bound
end UnionClosedBoundary
