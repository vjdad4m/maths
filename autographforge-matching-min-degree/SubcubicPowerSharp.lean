import SubcubicPowerZero

namespace SubcubicPowerSharp
open SimpleGraph Finset
open AutoGraphPowerBurning (power Observed)
open AutoGraphForge373 (round psd PSDSet WhiteConnected)
open SubcubicPowerZero (zero)

abbrev K4 : SimpleGraph (Fin 4) := ⊤

private theorem k4_cubic : K4.IsRegularOfDegree 3 := by simpa using (SimpleGraph.IsRegularOfDegree.top (V:=Fin 4))

private theorem k4_power : power K4 = 1 := by
  apply le_antisymm _ (PowerPositiveConsequences.power_pos K4)
  apply (Nat.sInf_le (s:={n | ∃ S : Finset (Fin 4), n=S.card ∧ ∀ v,Observed K4 S v}))
  refine ⟨{0},by simp,fun v=>?_⟩
  by_cases e : v=0
  · subst v
    exact Observed.root (by simp)
  · exact Observed.neighbor (by simp) (show K4.Adj v 0 from e)

private theorem two_white {S : Finset (Fin 4)} (size : S.card ≤ 2) {v : Fin 4} (vS : v∉S) :
    ∃ w, w∉S ∧ w≠v := by
  by_contra! h
  have incl : (univ : Finset (Fin 4)) ⊆ insert v S := by
    intro w _
    by_cases ws : w∈S
    · exact mem_insert_of_mem ws
    · exact mem_insert.mpr (.inl (h w ws))
  have b := Finset.card_le_card incl
  rw [card_univ, Fintype.card_fin,card_insert_of_notMem vS] at b
  omega

private theorem psd_ge_three : 3≤psd K4 := by
  apply le_csInf
  · exact ⟨4,univ,by decide,0,fun _=>mem_univ _⟩
  · rintro k ⟨S,eq,n,all⟩
    by_contra! small
    have size : S.card≤2 := by omega
    have stuck (j : ℕ) {v : Fin 4} (h : v∈round K4 S j) : v∈S := by
      induction j generalizing v with
      | zero => exact h
      | succ j ih =>
        rcases h with old | ⟨vw,a,blue,_,unique⟩
        · exact ih old
        · by_contra vs
          obtain ⟨w,ws,wv⟩ := two_white size vs
          have ww : w∉round K4 S j := fun z=>ws (ih z)
          have aw : K4.Adj a w := fun e=>ws (e ▸ ih blue)
          have conn : WhiteConnected K4 (round K4 S j) v w :=
            ⟨vw,ww,(show (K4.induce (round K4 S j)ᶜ).Adj ⟨v,vw⟩ ⟨w,ww⟩ from wv.symm).reachable⟩
          exact wv (unique w aw conn)
    have eq : S=univ := eq_univ_of_forall (fun v=>stuck n (all v))
    rw [eq,card_univ,Fintype.card_fin] at size
    omega

private theorem zero_ge_three : 3≤zero K4 := by
  apply le_csInf
  · exact ⟨4,univ,by decide,fun _ sub _ v=>sub (mem_univ v)⟩
  · rintro k ⟨S,rfl,h⟩
    exact psd_ge_three.trans (Nat.sInf_le
      (s:={n | ∃ T : Finset (Fin 4), n=T.card ∧ PSDSet K4 T})
      ⟨S,rfl,OrdinaryForcingPSD.ordinary_to_psd K4 S h⟩)

private theorem total_ge_three : 3≤CographPSD.totalForcingNumber K4 := by
  apply le_csInf
  · refine ⟨4,univ,by decide,fun X sub _=>eq_univ_of_forall (fun v=>sub (mem_univ v)),?_⟩
    intro v _
    exact ⟨v+1,mem_univ _,show K4.Adj v (v+1) from by fin_cases v <;> decide⟩
  · rintro k ⟨S,rfl,h,_⟩
    by_contra! small
    have stable : CographPSD.Stable K4 1 S := by
      intro a as ha v vn
      by_contra vs
      obtain ⟨w,ws,wv⟩ := two_white (by omega) vs
      have wa : w≠a := fun e=>ws (e ▸ as)
      have V : v ∈ K4.neighborFinset a \ S := mem_sdiff.mpr ⟨vn,vs⟩
      have W : w ∈ K4.neighborFinset a \ S :=
        mem_sdiff.mpr ⟨(K4.mem_neighborFinset _ _).mpr wa.symm,ws⟩
      exact wv (card_le_one.mp ha _ W _ V)
    have e := h S Subset.rfl stable
    rw [e,card_univ,Fintype.card_fin] at small
    omega

/-- K₄ attains the factor three for all three forcing comparisons. -/
theorem sharp :
    power K4 = 1 ∧ zero K4 = 3 ∧ psd K4 = 3 ∧ CographPSD.totalForcingNumber K4=3 := by
  have d (a : Fin 4) := (k4_cubic a).le
  have z := SubcubicPowerZero.zero_bound K4 d
  have p := SubcubicPowerZero.psd_bound K4 d
  have t := SubcubicPowerZero.total_bound K4 d
  rw [k4_power] at z p t
  exact ⟨k4_power,le_antisymm z zero_ge_three,le_antisymm p psd_ge_three,
    le_antisymm t total_ge_three⟩

#print axioms sharp
end SubcubicPowerSharp
