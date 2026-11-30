import CardinalityMixedRankProduct
import CardinalityWeightedRankComparison
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Normalized mean of a monotone function on Boolean ranks. The
proof compares its value at both ends of every regular bipartite
incidence edge. -/
theorem rat_powerset_layer_weight_density_le
    (T : Finset V) (f : Finset V→ℚ) (s t : ℕ) (st : s≤t)
    (increasing : ∀ A∈T.powersetCard s,∀ B∈T.powersetCard t,A⊆B→f A≤f B) :
    (∑ A∈T.powersetCard s,f A)*((T.powersetCard t).card:ℚ) ≤
    (∑ B∈T.powersetCard t,f B)*((T.powersetCard s).card:ℚ) := by
  classical
  let L := T.powersetCard s
  let U := T.powersetCard t
  let c := (T.card-s).choose (t-s)
  let d := t.choose s
  have up (A : Finset V) (a : A∈L) : (U.filter (A⊆·)).card=c := by
    obtain ⟨tA,as⟩ := mem_powersetCard.mp a
    exact (card_filter_powersetCard_subset A T t tA (as ▸ st)).trans (by rw [as])
  have down (B : Finset V) (b : B∈U) : (L.filter (·⊆B)).card=d := by
    obtain ⟨bT,bt⟩ := mem_powersetCard.mp b
    have e : L.filter (·⊆B)=B.powersetCard s := by
      ext A
      simp only [L,mem_filter,mem_powersetCard]
      exact ⟨fun ⟨⟨_,a⟩,b⟩ => ⟨b,a⟩,fun ⟨ab,a⟩ => ⟨⟨ab.trans bT,a⟩,ab⟩⟩
    rw [e,card_powersetCard,bt]
  have left (g : Finset V→ℚ) :
      (∑ A∈L,∑ B∈U,if A⊆B then g A else 0)=(∑ A∈L,g A)*c := by
    rw [sum_mul]
    apply sum_congr rfl
    intro A a
    rw [←sum_filter,sum_const,nsmul_eq_mul,up A a,mul_comm]
  have right (g : Finset V→ℚ) :
      (∑ A∈L,∑ B∈U,if A⊆B then g B else 0)=(∑ B∈U,g B)*d := by
    rw [sum_comm,sum_mul]
    apply sum_congr rfl
    intro B b
    rw [←sum_filter,sum_const,nsmul_eq_mul,down B b,mul_comm]
  have balance : (L.card:ℚ)*c=(U.card:ℚ)*d := by
    have h := (left (fun _ => 1)).symm.trans (right (fun _ => 1))
    simpa using h
  have part : (∑ A∈L,f A)*c≤(∑ B∈U,f B)*d := by
    rw [←left,←right]
    apply sum_le_sum
    intro a ha
    apply sum_le_sum
    intro b hb
    by_cases ab : a⊆b
    · simp only [if_pos ab]
      exact increasing a ha b hb ab
    · simp [ab]
  have dp : (0:ℚ)<d := by exact_mod_cast (Nat.choose_pos st : 0<d)
  apply le_of_mul_le_mul_right _ dp
  calc
    ((∑ A∈L,f A)*U.card)*d = ((∑ A∈L,f A)*c)*L.card := by
      rw [mul_assoc,←balance]
      ac_rfl
    _ ≤ ((∑ B∈U,f B)*d)*L.card := mul_le_mul_of_nonneg_right part (Nat.cast_nonneg _)
    _ = _ := by
      change _ = ((∑ B∈U,f B)*L.card)*d
      ac_rfl

theorem rank_bool_sum (m : ℕ) (f : Finset (Fin m)→ℚ) :
    (∑ A : Finset (Fin m),f A)=
      ∑ r∈range (m+1),∑ A∈(univ:Finset (Fin m)).powersetCard r,f A := by
  classical
  have ok : ∀ A∈(univ:Finset (Finset (Fin m))),A.card∈range (m+1) := by
    intro A _
    apply mem_range.mpr
    have h := card_le_card (subset_univ A)
    simpa using Nat.lt_succ_of_le h
  rw [←sum_fiberwise_of_maps_to ok f]
  apply sum_congr rfl
  intro r _
  have h : (univ:Finset (Finset (Fin m))).filter (fun A => A.card=r)=
      (univ:Finset (Fin m)).powersetCard r := by
    ext A
    simp [mem_powersetCard]
  rw [h]

/-- If the reference mass of a Boolean subset depends only on cardinality,
then every inclusion-monotone test is positively correlated with every
increasing rank-only test. Low or high ranks may have zero reference mass. -/
theorem rat_boolean_mixed_associated (m : ℕ) (c : ℕ→ℚ) (p : ∀ s,0≤c s) :
    ratMixedAssociated (fun A : Finset (Fin m) => c A.card) Finset.card := by
  classical
  intro f g fm gm
  let R := range (m+1)
  let Slice (s : ℕ) := (univ:Finset (Fin m)).powersetCard s
  let z (s : ℕ) : ℚ := (Slice s).card
  let d (s : ℕ) : ℚ := z s*c s
  let F (s : ℕ) : ℚ := (∑ A∈Slice s,f A)/z s
  have select (s : ℕ) (h : s∈R) : (Slice s).Nonempty := by
    apply card_pos.mp
    simp only [Slice,card_powersetCard,card_univ,Fintype.card_fin]
    exact Nat.choose_pos (by have := mem_range.mp h; omega)
  let rep (s : ℕ) : Finset (Fin m) := if h:s∈R then (select s h).choose else ∅
  let G (s : ℕ) : ℚ := g (rep s)
  have repr (s : ℕ) (h : s∈R) : (rep s).card=s := by
    have w := (mem_powersetCard.mp (select s h).choose_spec).2
    simpa only [rep,dif_pos h] using w
  have Gval (s : ℕ) (h : s∈R) (A : Finset (Fin m)) (a : A∈Slice s) : g A=G s := by
    have eq := (mem_powersetCard.mp a).2.trans (repr s h).symm
    exact le_antisymm (gm A (rep s) eq.le) (gm (rep s) A eq.ge)
  have zp (s : ℕ) (sR : s∈R) : 0<z s := by
    dsimp only [z]
    exact_mod_cast (card_pos.mpr (select s sR))
  have Fmono (s : ℕ) (sR : s∈R) (t : ℕ) (tR : t∈R) (h : s≤t) : F s≤F t := by
    apply (div_le_div_iff₀ (zp s sR) (zp t tR)).mpr
    exact rat_powerset_layer_weight_density_le univ f s t h (fun A _ B _ ab => fm ab)
  have Gmono (s : ℕ) (sR : s∈R) (t : ℕ) (tR : t∈R) (h : s≤t) : G s≤G t := by
    apply gm
    rwa [repr s sR,repr t tR]
  have fit (s : ℕ) (sR : s∈R) :
      d s*F s=c s*(∑ A∈Slice s,f A) := by
    unfold d F
    field_simp [ne_of_gt (zp s sR)]
  have factor (f₁ : Finset (Fin m)→ℚ) (F₁ : ℕ→ℚ)
      (h : ∀ s∈R,d s*F₁ s=∑ A∈Slice s,c s*f₁ A) :
      ratChainSum univ (fun A : Finset (Fin m) => c A.card) f₁=ratChainSum R d F₁ := by
    unfold ratChainSum
    rw [rank_bool_sum]
    apply sum_congr rfl
    intro s sR
    rw [h s sR]
    apply sum_congr rfl
    intro A A_s
    change c A.card*f₁ A=c s*f₁ A
    rw [(mem_powersetCard.mp A_s).2]
  have fF := factor f F (fun s sR => by rw [fit s sR,mul_sum])
  have gG := factor g G (fun s sR => by
    have h : (∑ A∈Slice s,c s*g A)=∑ _A∈Slice s,c s*G s :=
      sum_congr rfl (fun A a => by rw [Gval s sR A a])
    rw [h,sum_const,nsmul_eq_mul]
    unfold d z
    ring)
  have fg := factor (fun A => f A*g A) (fun s => F s*G s) (fun s sR => by
    rw [←mul_assoc,fit s sR,mul_sum,sum_mul]
    apply sum_congr rfl
    intro A a
    rw [Gval s sR A a,mul_assoc])
  have mass : (∑ A : Finset (Fin m),c A.card)=∑ s∈R,d s := by
    have h := factor (fun _ => 1) (fun _ => 1) (fun s _ => by
      simp [d,z,sum_const,nsmul_eq_mul])
    simpa only [ratChainSum,mul_one] using h
  rw [fF,gG,fg,mass]
  have cov := rat_ordered_rank_covariance R d F G (fun s _ => mul_nonneg (Nat.cast_nonneg _) (p s))
    Fmono Gmono
  exact cov

#print axioms rat_powerset_layer_weight_density_le
#print axioms rat_boolean_mixed_associated
end UnionClosedBoundary
