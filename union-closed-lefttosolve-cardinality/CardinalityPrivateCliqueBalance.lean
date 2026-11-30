import CardinalityPrivateCliqueLayers

namespace UnionClosedBoundary
open Finset

/-- The incomplete edge signatures separate the selected vertices.
The full signatures may coincide, but they are always nonnegative
and can be left out of the lower-bound calculation. -/
private theorem clique_stable_board_score
    (n : ℕ) (hn : 4≤n) (J : Finset (Finset (CliqueCoordinate n)))
    (board : J⊆cliqueBoard n) (stable : ∀ A∈J,∀ C∈cliqueModule n,A∪C∈J)
    (f : Finset (CliqueCoordinate n)→ℤ) (w : ℕ→ℤ)
    (lower : ∀ S U : Finset (Fin n),S⊆U→w S.card≤f (cliqueState n S U))
    (full : ∀ S U : Finset (Fin n),n-1≤S.card→S⊆U→0≤f (cliqueState n S U))
    (ranks : ∀ s t,w s<0→0≤w t→s≤t)
    (ref : 0≤∑ s∈range (n-1),w s*cliqueRankMass n s) :
    0≤∑ A∈J,f A := by
  classical
  let R := range (n-1)
  let Select := (univ : Finset (Fin n)).powerset.filter (fun S => S.card∈R)
  let Pack := Select.sigma (cliqueLayer n J)
  let chart (p : Σ _ : Finset (Fin n),Finset (Fin n)) := cliqueState n p.1 p.2
  let Faces := Pack.image chart
  have rankWin : 0≤∑ s∈R,w s*(cliqueLayerCount n J s:ℤ) := by
    apply score_nonnegative_of_cross_rank_density R (cliqueRankMass n)
      (fun s => (cliqueLayerCount n J s:ℤ)) w
    · intro a _
      unfold cliqueRankMass
      positivity
    · intro a _
      exact Int.natCast_nonneg _
    · intro a ar az
      have an := (mem_range.mp ar)
      have p : 0<cliqueRankMass n a := by
        unfold cliqueRankMass
        have o := Nat.choose_pos (show a≤n by omega)
        have oi : 0<(n.choose a:ℤ) := by exact_mod_cast o
        positivity
      omega
    · exact ref
    · intro a _ b bR ha hb
      exact clique_normalized_means_cross n J stable a b (ranks a b ha hb)
        (by have h := mem_range.mp bR; omega)
  have chartInfo (P : Σ _ : Finset (Fin n),Finset (Fin n)) (p : P∈Pack) :
      P.1.card∈R ∧ P.1⊆P.2 ∧ chart P∈J := by
    obtain ⟨small,step⟩ := mem_sigma.mp p
    exact ⟨(mem_filter.mp small).2,(mem_filter.mp step).2⟩
  have chartInj : Set.InjOn chart (↑Pack : Set (Σ _ : Finset (Fin n),Finset (Fin n))) := by
    rintro ⟨S,U⟩ s ⟨P,Q⟩ p eq
    have sr := mem_range.mp (chartInfo ⟨S,U⟩ s).1
    have pr := mem_range.mp (chartInfo ⟨P,Q⟩ p).1
    change S.card < n-1 at sr
    change P.card < n-1 at pr
    obtain ⟨rfl,rfl⟩ := clique_missing_edge_recover n S U P Q (by omega) (by omega) eq
    rfl
  have sub : Faces⊆J := by
    intro A a
    obtain ⟨p,pr,rfl⟩ := mem_image.mp a
    exact (chartInfo p pr).2.2
  have left (A : Finset (CliqueCoordinate n)) (a : A∈J) (na : A∉Faces) : 0≤f A := by
    obtain ⟨S,U,su,rfl⟩ := (clique_mem_board n A).mp (board a)
    by_cases sr : S.card∈R
    · exfalso
      exact na (mem_image.mpr ⟨⟨S,U⟩,mem_sigma.mpr
        ⟨mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),sr⟩,
          mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),su,a⟩⟩,rfl⟩)
    · exact full S U (le_of_not_gt (fun h => sr (mem_range.mpr h))) su
  have grouped :
      (∑ p∈Pack,w p.1.card) = ∑ s∈R,w s*(cliqueLayerCount n J s:ℤ) := by
    rw [sum_sigma]
    have stage :
        (∑ S∈Select,∑ U∈cliqueLayer n J S,w S.card) =
          ∑ S∈Select,w S.card*((cliqueLayer n J S).card:ℤ) := by
      apply sum_congr rfl
      intro S _
      rw [sum_const,nsmul_eq_mul,mul_comm]
    rw [stage]
    have hits : ∀ S∈Select,S.card∈R := fun _ h => (mem_filter.mp h).2
    rw [←sum_fiberwise_of_maps_to hits (fun S => w S.card*((cliqueLayer n J S).card:ℤ))]
    apply sum_congr rfl
    intro s sr
    have eq : Select.filter (fun S => S.card=s)=(univ:Finset (Fin n)).powersetCard s := by
      ext S
      simp only [Select,mem_filter,mem_powerset,mem_powersetCard]
      exact ⟨fun ⟨⟨a,_⟩,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨⟨a,b.symm ▸ sr⟩,b⟩⟩
    rw [eq,cliqueLayerCount,Nat.cast_sum,mul_sum]
    apply sum_congr rfl
    intro S ss
    rw [(mem_powersetCard.mp ss).2]
  calc
    0 ≤ ∑ p∈Pack,w p.1.card := by rwa [grouped]
    _ ≤ ∑ p∈Pack,f (chart p) := sum_le_sum (fun p hp => lower p.1 p.2 (chartInfo p hp).2.1)
    _ = ∑ A∈Faces,f A := (sum_image chartInj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub left

/-- Any admissible stable local collection has a nonnegative
ordinary and weighted aggregate on the private clique edges.
Only Boolean rank moments depend on the size of the clique. -/
theorem private_clique_stable_board_law
    (n : ℕ) (hn : 4≤n) (J : Finset (Finset (CliqueCoordinate n)))
    (board : J⊆cliqueBoard n) (stable : ∀ A∈J,∀ C∈cliqueModule n,A∪C∈J) :
    (0≤∑ A∈J,memberBlockScore (cliquePrivateSet n) A) ∧
      (0≤∑ A∈J,gateImbalance (cliquePrivateSet n) A) := by
  have high (S : Finset (Fin n)) (s : n-1≤S.card) : 0<cliquePrivateImbalance n S.card := by
    have missing : cliquePrivateMissing n S.card=0 := by
      unfold cliquePrivateMissing
      rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
    unfold cliquePrivateImbalance
    rw [missing,mul_zero,sub_zero]
    exact_mod_cast (Nat.choose_pos (show 2≤n by omega))
  have wRanks (s t : ℕ) (a : cliqueIntrinsicLower n s<0) (b : 0≤cliqueIntrinsicLower n t) : s≤t := by
    have aa := (clique_intrinsic_lower_sign n s hn).mp a
    have bb : 0<cliquePrivateImbalance n t := by
      have hn' := (clique_intrinsic_lower_sign n t hn).not.mp (not_lt_of_ge b)
      omega
    by_contra! ge
    exact (not_lt_of_ge (clique_private_imbalance_mono n ge.le)) (aa.trans_lt bb)
  have oRanks (s t : ℕ) (a : cliquePrivateImbalance n s<0) (b : 0≤cliquePrivateImbalance n t) : s≤t := by
    by_contra! ge
    exact (not_lt_of_ge (clique_private_imbalance_mono n ge.le)) (a.trans_le b)
  constructor
  · refine clique_stable_board_score n hn J board stable _ (cliqueIntrinsicLower n)
      (clique_state_weighted_lower n) ?_ wRanks (by simpa only [mul_comm] using clique_weighted_baseline n hn)
    intro S U s su
    have a : 0≤cliqueIntrinsicLower n S.card := le_of_not_gt (fun h =>
      (not_lt_of_ge ((clique_intrinsic_lower_sign n S.card hn).mp h)) (high S s))
    exact a.trans (clique_state_weighted_lower n S U su)
  · refine clique_stable_board_score n hn J board stable _ (cliquePrivateImbalance n)
      (fun S U _ => (clique_state_ordinary n S U).ge) ?_ oRanks
      (by simpa only [mul_comm] using clique_ordinary_baseline n hn)
    intro S U s _
    rw [clique_state_ordinary]
    exact (high S s).le

#print axioms private_clique_stable_board_law
end UnionClosedBoundary
