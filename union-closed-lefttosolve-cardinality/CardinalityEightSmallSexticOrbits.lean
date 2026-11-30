import CardinalityEightSexticOrbitFamilies
import CardinalityEightSexticOrbitQuartics5
import CardinalityEightSexticOrbitQuartics6
import CardinalityEightSexticOrbitQuartics7
import CardinalityEightSexticOrbitQuartics8
import CardinalityEightFourSexticQuarticsBoard
import CardinalityEightUniversalQuarticCoverage
import CardinalityEightDenseIncidence
import CardinalityEightSexticStar

namespace UnionClosedBoundary
open Finset EightOneSeven TwoSexticQuartics ThreeSexticNormalize FourSexticNormalize SexticOrbits
variable {V : Type*} [DecidableEq V]

private def orbitLimit (s : ℕ) : ℕ := if s = 4 then 16 else quarticLimit s

/-- The small sextic profiles bound the number of quartics, with one
exception: a seven-sextic star has a common missing point. -/
theorem eight_small_sextic_orbit_quartic_bound (F : Finset (Finset V)) (U : Finset V) (n : ℕ)
    (hU : U.card = 8) (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hs : (F.filter (fun A => A.card = 6)).card = n) (hlo : 4 ≤ n) (hhi : n ≤ 8)
    (ht : 15 ≤ (F.filter (fun A => A.card = 3)).card) :
    (n = 7 ∧ ∃ x ∈ U, ∀ A ∈ F, A.card = 6 → x ∉ A) ∨
      (F.filter (fun A => A.card = 4)).card ≤ orbitLimit n := by
  classical
  obtain ⟨enc,i,hi,hmask,rank,join,inj,hShape,bitAt⟩ :=
    encode_sextic_orbit_family F U n hU hsub hs hlo hhi
  let S := F.filter (fun A => A.card = 6)
  let Q := F.filter (fun A => A.card = 4)
  let M := S.image enc
  let X := Q.image enc
  have hM0 : M = profile n i := hShape
  have hb : (n = 7 ∧ commonGap M) ∨
      searchPairedClique (fun a b => allowed M (a ||| b)) 70 (orbitLimit n+1) (covered M 4) = false := by
    by_cases hn : n = 4
    · have vv : ∀ i ∈ indices 4, shape4 (profile 4 i) := by decide +kernel
      have ii : i ∈ indices 4 := hn ▸ hi
      have eqM : M = profile 4 i := hM0.trans (by rw [hn])
      have h := quarticProfile4_checked M (eqM.symm ▸ vv i ii)
      right
      rw [orbitLimit,if_pos hn]
      exact h
    have v : quarticAudit n i := by
      rcases (show n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 by omega) with rfl|rfl|rfl|rfl
      · exact qProfile5 i hi
      · exact qProfile6 i hi
      · exact qProfile7 i hi
      · exact qProfile8 i hi
    unfold quarticAudit at v
    dsimp only at v
    rw [← hM0] at v
    simpa only [orbitLimit,if_neg hn] using v
  rcases hb with ⟨h7,k,hk⟩|hb
  · left
    refine ⟨h7,?_⟩
    obtain ⟨x,hx,hxk⟩ := bitAt k
    refine ⟨x,hx,?_⟩
    intro A hA hA6 hxA
    have eq := hk (enc A) (mem_image_of_mem _ (mem_filter.mpr ⟨hA,hA6⟩))
    have contra := (hxk A hA).mpr hxA
    rw [eq] at contra
    contradiction
  right
  have xCard : X.card = Q.card := card_image_of_injOn (fun A ha B hb hh =>
    inj _ (hsub _ (mem_filter.mp ha).1) _ (hsub _ (mem_filter.mp hb).1) hh)
  have hX (a : ℕ) (ha : a ∈ X) : a ∈ covered M 4 := by
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
    obtain ⟨hAF,hA4⟩ := mem_filter.mp hA
    obtain ⟨D,hD,hD6,hAD⟩ := eight_all_quartics_covered_at_fifteen F U hU hsub hu ht A hAF hA4
    have dm : enc D ∈ M := mem_image_of_mem _ (mem_filter.mpr ⟨hD,hD6⟩)
    have dl : enc D ∈ sextics := List.mem_filter.mpr ⟨List.mem_range.mpr (hmask _ hD),
      by rw [rank _ hD,hD6]; rfl⟩
    apply List.mem_filter.mpr
    refine ⟨?_,?_⟩
    · change enc A ∈ quarts
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (hmask _ hAF),by rw [rank _ hAF,hA4]; rfl⟩
    · apply List.any_eq_true.mpr
      refine ⟨enc D,List.mem_filter.mpr ⟨dl,decide_eq_true_eq.mpr dm⟩,?_⟩
      simp only [contained,beq_iff_eq,← join,union_eq_right.mpr hAD]
  have good (a : ℕ) (ha : a ∈ X) (b : ℕ) (hb : b ∈ X) (_ : a ≠ b) :
      allowed M (a ||| b) = true := by
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
    have wh := hu _ (mem_filter.mp hA).1 _ (mem_filter.mp hB).1
    simp only [← join,allowed,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq,rank _ wh]
    by_cases he : (A ∪ B).card = 6
    · exact Or.inr (mem_image_of_mem _ (mem_filter.mpr ⟨wh,he⟩))
    · exact Or.inl he
  by_contra hn
  change ¬ Q.card ≤ orbitLimit n at hn
  have hd : orbitLimit n+1 ≤ X.card := by omega
  have check := searchPairedClique_complete (fun a b => allowed M (a ||| b)) 70 (orbitLimit n+1)
    (covered M 4) (coveredQuarticsLen _) X hX hd good
  exact Bool.noConfusion (hb.symm.trans check)

/-- Four to eight sextics at eight points: use a quartic cap from the
sextic profile and the triple incidences, or the seven-point star support. -/
theorem cardinalityWeighted_eight_small_sextic_orbits
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hslo : 4 ≤ (F.filter (fun A => A.card = 6)).card)
    (hshi : (F.filter (fun A => A.card = 6)).card ≤ 8)
    (he4 : (F.filter (fun A => A.card = 6)).card = 4 ∧
      3 ≤ (F.filter (fun A => A.card = 7)).card ∨
      4 ≤ (F.filter (fun A => A.card = 7)).card) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let S := F.filter (fun A => A.card = 6)
  let T := F.filter (fun A => A.card = 3)
  let Q := F.filter (fun A => A.card = 4)
  let P := F.filter (fun A => A.card = 5)
  let E := F.filter (fun A => A.card = 7)
  change 4 ≤ S.card at hslo
  change S.card ≤ 8 at hshi
  change S.card = 4 ∧ 3 ≤ E.card ∨ 4 ≤ E.card at he4
  by_cases ht : T.card ≤ 17
  · exact cardinalityWeighted_eight_seventeen_or_more_sixes F U htop hU hsub hu hmin (Or.inl ht)
  have h15 : 15 ≤ T.card := by omega
  have audit := eight_small_sextic_orbit_quartic_bound F U S.card hU hsub hu rfl hslo hshi h15
  change (S.card = 7 ∧ ∃ x ∈ U, ∀ A ∈ F, A.card = 6 → x ∉ A) ∨
    Q.card ≤ orbitLimit S.card at audit
  rcases audit with ⟨hs7,x,hx,hxS⟩|hQcap
  · let D := U.erase x
    have hD : D.card = 7 := by rw [card_erase_of_mem hx,hU]
    have e2 : 2 ≤ E.card := by omega
    apply cardinalityWeighted_eight_seven_point_support F U D htop hU hD (erase_subset ..)
      hsub hu hmin hslo e2
    have w (A : Finset V) (ha : A ∈ F) (h6 : A.card = 6) : A ⊆ D := fun y hy =>
      mem_erase.mpr ⟨fun e => hxS _ ha h6 (e ▸ hy),hsub _ ha hy⟩
    intro A ha hA
    rcases hA with h3|h4|h6
    · obtain ⟨B,hB,h6,hab⟩ := eight_all_triples_covered_at_fourteen F U hU hsub hu (by
        change 14 ≤ T.card; omega) A ha h3
      exact hab.trans (w _ hB h6)
    · obtain ⟨B,hB,h6,hab⟩ := eight_all_quartics_covered_at_fifteen F U hU hsub hu h15 A ha h4
      exact hab.trans (w _ hB h6)
    · exact w A ha h6
  by_cases hs4 : S.card = 4
  · have q16 : Q.card ≤ 16 := by simpa [orbitLimit,hs4] using hQcap
    have pb := eight_triples_pair_budget F U hU hsub hu
    change T.card*(T.card-1) ≤ 12*Q.card+30*P.card+20*S.card at pb
    have z : ((T.card*(T.card-1) : ℕ) : ℤ) ≤
        12*(Q.card : ℤ)+30*(P.card : ℤ)+20*(S.card : ℤ) := by exact_mod_cast pb
    rw [Nat.cast_mul,Int.ofNat_sub (show 1 ≤ T.card by omega)] at z
    norm_num only [Nat.cast_one] at z
    have ze : (3 : ℤ) ≤ E.card := by exact_mod_cast (show 3 ≤ E.card by omega)
    have zq : (Q.card : ℤ) ≤ 16 := by exact_mod_cast q16
    have zs : (S.card : ℤ) = 4 := by exact_mod_cast hs4
    have result : 11*(T.card : ℤ)+4*(Q.card : ℤ) ≤ 63+7*(P.card : ℤ)+22*(S.card : ℤ)+41*(E.card : ℤ) := by
      nlinarith [sq_nonneg (14*(T.card : ℤ)-337)]
    exact cardinalityWeighted_eight_direct_rank_credit F U htop hU hsub hmin (by exact_mod_cast result)
  have eb : 4 ≤ E.card := by omega
  have base22 : 242+4*Q.card ≤ 63+22*S.card+41*E.card := by
    rcases (show S.card = 5 ∨ S.card = 6 ∨ S.card = 7 ∨ S.card = 8 by omega) with h|h|h|h <;>
      rw [h] at hQcap ⊢ <;> norm_num [orbitLimit,quarticLimit] at hQcap ⊢ <;> omega
  have base23 : 253+4*Q.card ≤ 70+22*S.card+41*E.card := by
    rcases (show S.card = 5 ∨ S.card = 6 ∨ S.card = 7 ∨ S.card = 8 by omega) with h|h|h|h <;>
      rw [h] at hQcap ⊢ <;> norm_num [orbitLimit,quarticLimit] at hQcap ⊢ <;> omega
  have inc := eight_triple_quintic_sextic_incidence F U hU hsub hu
  change 10*T.card ≤ 224+6*P.card ∧ T.card ≤ 28+S.card at inc
  apply cardinalityWeighted_eight_direct_rank_credit F U htop hU hsub hmin
  change 11*T.card+4*Q.card ≤ 63+7*P.card+22*S.card+41*E.card
  by_cases h22 : T.card ≤ 22 <;> omega

#print axioms cardinalityWeighted_eight_small_sextic_orbits
end UnionClosedBoundary
