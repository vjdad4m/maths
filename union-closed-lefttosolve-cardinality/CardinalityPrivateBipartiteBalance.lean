import CardinalityPrivateBipartiteLayers
import CardinalityRationalRankCovariance

namespace UnionClosedBoundary
open Finset

private theorem bip_sum_proper_ranks (m : ℕ) (w : Finset (Fin m)→ℤ) :
    (∑ S∈(univ:Finset (Fin m)).powerset.filter (fun S => S.card<m),w S) =
      ∑ s∈range m,∑ S∈(univ:Finset (Fin m)).powersetCard s,w S := by
  classical
  let Good := (univ:Finset (Fin m)).powerset.filter (fun S => S.card<m)
  have hits : ∀ S∈Good,S.card∈range m := fun S h => mem_range.mpr (mem_filter.mp h).2
  change (∑ S∈Good,w S)=_
  rw [←sum_fiberwise_of_maps_to hits w]
  apply sum_congr rfl
  intro s sr
  have eq : Good.filter (fun S => S.card=s)=(univ:Finset (Fin m)).powersetCard s := by
    ext S
    simp only [Good,mem_filter,mem_powerset,mem_powersetCard]
    exact ⟨fun ⟨⟨a,_⟩,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨⟨a,b.symm ▸ mem_range.mp sr⟩,b⟩⟩
  rw [eq]

private theorem bip_rank_pay
    (a b : ℕ) (hp : 0<a) (hq : 0<b) (J : Finset (Finset (BipCoordinate a b)))
    (stable : ∀ A∈J,∀ C∈bipModule a b,A∪C∈J) (w : ℕ→ℕ→ℤ)
    (wl : ∀ s s' t,s≤s'→w s t≤w s' t)
    (wr : ∀ s t t',t≤t'→w s t≤w s t')
    (ref : 0≤bipReferenceSum a b w) :
    0≤∑ s∈range a,∑ t∈range b,(bipLayerCount a b J s t:ℤ)*w s t := by
  let c (s : ℕ) : ℚ := cliqueRankMass a s
  let d (t : ℕ) : ℚ := cliqueRankMass b t
  let obs (s t : ℕ) : ℚ := bipLayerCount a b J s t
  let q (s t : ℕ) : ℚ := w s t
  have pos (n s : ℕ) (h : s<n) : 0<cliqueRankMass n s := by
    unfold cliqueRankMass
    have p := Nat.choose_pos h.le
    have pp : 0<(n.choose s:ℤ) := by exact_mod_cast p
    positivity
  have cp (s : ℕ) (h : s∈range a) : 0<c s := by
    dsimp [c]
    exact_mod_cast pos a s (mem_range.mp h)
  have dp (t : ℕ) (h : t∈range b) : 0<d t := by
    dsimp [d]
    exact_mod_cast pos b t (mem_range.mp h)
  have base : 0≤ratRankWeightedProduct (range a) (range b) c d q := by
    have eq : ((bipReferenceSum a b w:ℤ):ℚ)=ratRankWeightedProduct (range a) (range b) c d q := by
      unfold bipReferenceSum ratRankWeightedProduct ratRankWeightedSum
      simp only [Int.cast_sum,Int.cast_mul]
      apply sum_congr rfl
      intro s _
      rw [mul_sum]
      apply sum_congr rfl
      intro t _
      dsimp [c,d,q]
      ring
    rw [←eq]
    exact_mod_cast ref
  have lc (t : ℕ) (tR : t∈range b) (s : ℕ) (sR : s∈range a)
      (s' : ℕ) (sR' : s'∈range a) (le : s≤s') :
      obs s t/(c s*d t)≤obs s' t/(c s'*d t) := by
    apply (div_le_div_iff₀ (mul_pos (cp s sR) (dp t tR)) (mul_pos (cp s' sR') (dp t tR))).mpr
    have h := bip_normalized_left_cross a b J stable s s' t le (mem_range.mp sR').le
    have h' : obs s t*c s'≤obs s' t*c s := by
      dsimp [obs,c]
      exact_mod_cast h
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h' (dp t tR).le
  have rc (s : ℕ) (sR : s∈range a) (t : ℕ) (tR : t∈range b)
      (t' : ℕ) (tR' : t'∈range b) (le : t≤t') :
      obs s t/(c s*d t)≤obs s t'/(c s*d t') := by
    apply (div_le_div_iff₀ (mul_pos (cp s sR) (dp t tR)) (mul_pos (cp s sR) (dp t' tR'))).mpr
    have h := bip_normalized_right_cross a b J stable s t t' le (mem_range.mp tR').le
    have h' : obs s t*d t'≤obs s t'*d t := by
      dsimp [obs,d]
      exact_mod_cast h
    calc
      _ = c s*(obs s t*d t') := by ring
      _ ≤ c s*(obs s t'*d t) := mul_le_mul_of_nonneg_left h' (cp s sR).le
      _ = _ := by ring
  have o := rat_rank_score_of_normalized_product (range a) (range b)
    ⟨0,mem_range.mpr hp⟩ ⟨0,mem_range.mpr hq⟩ c d obs q cp dp
    (fun _ _ _ _ => Nat.cast_nonneg _) (fun t _ s _ r _ sr => by dsimp [q]; exact_mod_cast wl s r t sr)
    (fun s _ t _ r _ tr => by dsimp [q]; exact_mod_cast wr s t r tr) lc rc base
  dsimp [obs,q] at o
  exact_mod_cast o

private theorem bip_stable_board_score
    (a b : ℕ) (hp : 0<a) (hq : 0<b) (J : Finset (Finset (BipCoordinate a b)))
    (board : J⊆bipBoard a b) (stable : ∀ A∈J,∀ C∈bipModule a b,A∪C∈J)
    (f : Finset (BipCoordinate a b)→ℤ) (w : ℕ→ℕ→ℤ)
    (lower : ∀ S U : Finset (BipVertex a b),S⊆U→w S.toLeft.card S.toRight.card≤f (bipState a b S U))
    (full : ∀ S U : Finset (BipVertex a b),a≤S.toLeft.card ∨ b≤S.toRight.card→0≤f (bipState a b S U))
    (wl : ∀ s s' t,s≤s'→w s t≤w s' t) (wr : ∀ s t t',t≤t'→w s t≤w s t')
    (ref : 0≤bipReferenceSum a b w) :
    0≤∑ A∈J,f A := by
  classical
  let SL := (univ:Finset (Fin a)).powerset.filter (fun S => S.card<a)
  let SR := (univ:Finset (Fin b)).powerset.filter (fun T => T.card<b)
  let Pack := (SL ×ˢ SR).sigma (fun z => bipLayer a b J (z.1.disjSum z.2))
  let chart (p : Σ _ : Finset (Fin a)×Finset (Fin b),Finset (BipVertex a b)) :=
    bipState a b (p.1.1.disjSum p.1.2) p.2
  let Faces := Pack.image chart
  have info (p : Σ _ : Finset (Fin a)×Finset (Fin b),Finset (BipVertex a b)) (pp : p∈Pack) :
      p.1.1.card<a ∧ p.1.2.card<b ∧ p.1.1.disjSum p.1.2⊆p.2 ∧ chart p∈J := by
    obtain ⟨l,layer⟩ := mem_sigma.mp pp
    obtain ⟨u,v⟩ := mem_product.mp l
    exact ⟨(mem_filter.mp u).2,(mem_filter.mp v).2,(mem_filter.mp layer).2⟩
  have inj : Set.InjOn chart (↑Pack : Set (Σ _ : Finset (Fin a)×Finset (Fin b),Finset (BipVertex a b))) := by
    rintro ⟨⟨A,B⟩,U⟩ h ⟨⟨C,D⟩,V⟩ k eq
    obtain ⟨hA,hB,_,_⟩ := info _ h
    obtain ⟨hC,hD,_,_⟩ := info _ k
    have iv := bip_state_recover a b (A.disjSum B) U (C.disjSum D) V
      (by simpa using hA) (by simpa using hB) (by simpa using hC) (by simpa using hD) eq
    obtain ⟨rfl,rfl⟩ := disjSum_inj.mp iv.1
    obtain rfl := iv.2
    rfl
  have inside : Faces⊆J := by
    intro A aa
    obtain ⟨p,pp,rfl⟩ := mem_image.mp aa
    exact (info p pp).2.2.2
  have outside (A : Finset (BipCoordinate a b)) (aa : A∈J) (na : A∉Faces) : 0≤f A := by
    obtain ⟨S,U,su,rfl⟩ := (bip_mem_board a b A).mp (board aa)
    by_cases good : S.toLeft.card<a∧S.toRight.card<b
    · exfalso
      have he : S.toLeft.disjSum S.toRight=S := toLeft_disjSum_toRight
      refine na (mem_image.mpr ⟨⟨(S.toLeft,S.toRight),U⟩,?_ ,?_⟩)
      · refine mem_sigma.mpr ⟨mem_product.mpr
          ⟨mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),good.1⟩,
            mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),good.2⟩⟩,?_⟩
        apply mem_filter.mpr
        exact ⟨mem_powerset.mpr (subset_univ _),by simpa only [he] using And.intro su aa⟩
      · change bipState a b (S.toLeft.disjSum S.toRight) U=bipState a b S U
        rw [he]
    · exact full S U (by omega)
  have grouped :
      (∑ p∈Pack,w p.1.1.card p.1.2.card)=
        ∑ s∈range a,∑ t∈range b,(bipLayerCount a b J s t:ℤ)*w s t := by
    rw [sum_sigma]
    have pGroup :
        (∑ x∈SL ×ˢ SR,∑ U∈bipLayer a b J (x.1.disjSum x.2),w x.1.card x.2.card)=
          ∑ x∈SL ×ˢ SR,((bipLayer a b J (x.1.disjSum x.2)).card:ℤ)*w x.1.card x.2.card := by
      apply sum_congr rfl
      intro x _
      rw [sum_const,nsmul_eq_mul]
    rw [pGroup,sum_product]
    change (∑ S∈SL,∑ T∈SR,((bipLayer a b J (S.disjSum T)).card:ℤ)*w S.card T.card)=_
    unfold SL
    rw [bip_sum_proper_ranks]
    apply sum_congr rfl
    intro s hs
    have sep (S : Finset (Fin a)) (ss : S∈(univ:Finset (Fin a)).powersetCard s) :
        (∑ T∈SR,((bipLayer a b J (S.disjSum T)).card:ℤ)*w S.card T.card)=
          ∑ t∈range b,∑ T∈(univ:Finset (Fin b)).powersetCard t,
            ((bipLayer a b J (S.disjSum T)).card:ℤ)*w s t := by
      rw [(mem_powersetCard.mp ss).2]
      unfold SR
      rw [bip_sum_proper_ranks]
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro T tT
      rw [(mem_powersetCard.mp tT).2]
    rw [sum_congr rfl sep,sum_comm]
    apply sum_congr rfl
    intro t _
    unfold bipLayerCount
    simp only [Nat.cast_sum,sum_mul]
  calc
    0 ≤ ∑ p∈Pack,w p.1.1.card p.1.2.card := by
      rw [grouped]
      exact bip_rank_pay a b hp hq J stable w wl wr ref
    _ ≤ ∑ p∈Pack,f (chart p) := by
      apply sum_le_sum
      intro p pp
      have h := lower (p.1.1.disjSum p.1.2) p.2 (info p pp).2.2.1
      simpa [chart] using h
    _ = ∑ A∈Faces,f A := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inside outside

private theorem bip_imbalance_left (a b s s' t : ℕ) (h : s≤s') :
    bipPrivateImbalance a b s t≤bipPrivateImbalance a b s' t := by
  have f : ((a-s':ℕ):ℤ)≤((a-s:ℕ):ℤ) := by exact_mod_cast Nat.sub_le_sub_left h a
  have m := Int.mul_le_mul_of_nonneg_right f (Int.natCast_nonneg (b-t))
  unfold bipPrivateImbalance bipPrivateMissing
  omega

private theorem bip_imbalance_right (a b s t t' : ℕ) (h : t≤t') :
    bipPrivateImbalance a b s t≤bipPrivateImbalance a b s t' := by
  have f : ((b-t':ℕ):ℤ)≤((b-t:ℕ):ℤ) := by exact_mod_cast Nat.sub_le_sub_left h b
  have m := Int.mul_le_mul_of_nonneg_left f (Int.natCast_nonneg (a-s))
  unfold bipPrivateImbalance bipPrivateMissing
  omega

private theorem bip_full_private (a b : ℕ) (S U : Finset (BipVertex a b))
    (h : a≤S.toLeft.card∨b≤S.toRight.card) : bipPrivateSet a b⊆bipState a b S U := by
  intro x p
  cases x with
  | inl v => simp [bipPrivateSet] at p
  | inr e =>
    rw [bip_state_edge]
    rcases h with h|h
    · have t : S.toLeft=(univ:Finset (Fin a)) :=
        eq_of_subset_of_card_le (subset_univ _) (by simpa using h)
      exact Or.inl (mem_toLeft.mp (t.symm ▸ mem_univ e.1))
    · have t : S.toRight=(univ:Finset (Fin b)) :=
        eq_of_subset_of_card_le (subset_univ _) (by simpa using h)
      exact Or.inr (mem_toRight.mp (t.symm ▸ mem_univ e.2))

/-- Product-rank law for the complete bipartite private module. -/
theorem private_bipartite_stable_board_law
    (a b : ℕ) (ha : 4≤a) (hb : 4≤b) (J : Finset (Finset (BipCoordinate a b)))
    (board : J⊆bipBoard a b) (stable : ∀ A∈J,∀ C∈bipModule a b,A∪C∈J) :
    (0≤∑ A∈J,memberBlockScore (bipPrivateSet a b) A) ∧
      (0≤∑ A∈J,gateImbalance (bipPrivateSet a b) A) := by
  have f (S U : Finset (BipVertex a b)) (h : a≤S.toLeft.card∨b≤S.toRight.card) :
      0≤memberBlockScore (bipPrivateSet a b) (bipState a b S U) := by
    unfold memberBlockScore
    exact sum_nonneg (fun x xx => by simp [contribution,bip_full_private a b S U h xx])
  have o (S U : Finset (BipVertex a b)) (h : a≤S.toLeft.card∨b≤S.toRight.card) :
      0≤gateImbalance (bipPrivateSet a b) (bipState a b S U) := by
    rw [gateImbalance,inter_eq_right.mpr (bip_full_private a b S U h)]
    omega
  have wl (s s' t : ℕ) (le : s≤s') : bipAffineLower a b s t≤bipAffineLower a b s' t := by
    unfold bipAffineLower
    exact sub_le_sub_right (Int.mul_le_mul_of_nonneg_left (bip_imbalance_left a b s s' t le)
      (by positivity)) _
  have wr (s t t' : ℕ) (le : t≤t') : bipAffineLower a b s t≤bipAffineLower a b s t' := by
    unfold bipAffineLower
    exact sub_le_sub_right (Int.mul_le_mul_of_nonneg_left (bip_imbalance_right a b s t t' le)
      (by positivity)) _
  have w := bip_stable_board_score a b (by omega) (by omega) J board stable
    (fun A => 8*memberBlockScore (bipPrivateSet a b) A) (bipAffineLower a b)
    (fun S U _ => bip_state_weighted_lower a b S U) (fun S U h => mul_nonneg (by decide) (f S U h))
    wl wr (bip_weighted_baseline a b ha hb)
  rw [←mul_sum] at w
  refine ⟨by omega,?_⟩
  exact bip_stable_board_score a b (by omega) (by omega) J board stable
    (gateImbalance (bipPrivateSet a b)) (bipPrivateImbalance a b)
    (fun S U _ => (bip_state_ordinary a b S U).ge) o
    (bip_imbalance_left a b) (bip_imbalance_right a b) (bip_ordinary_baseline a b ha hb)

#print axioms private_bipartite_stable_board_law
end UnionClosedBoundary
