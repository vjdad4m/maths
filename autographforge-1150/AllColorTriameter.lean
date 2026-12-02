import SetRainbowTriameter

/-! Except at k=3, a single weighted count determines the best factor. -/
namespace TreeTriameter.SetLabels
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def factorNum (k : ℕ) : ℕ := if k=1 then 6 else if k=2 then 4 else if k=3 then 8 else 2
def factorDen (k : ℕ) : ℕ := if k=3 then 3 else 1

private theorem fixed_component_factor {k : ℕ} (hk : 0<k) (neq : k≠3) (acy : G.IsAcyclic)
    {f : V→Finset (Fin k)} (hf : DegreeTwoRainbow.Rainbow G f)
    (a b c : V) (ab : G.Reachable a b) (ca : G.Reachable c a) :
    G.dist a b+G.dist b c+G.dist c a≤factorNum k*(∑ x,(f x).card) := by
  classical
  obtain ⟨H,m,S,HC,mem,hm,degree,distance⟩ := span_budget acy a b c ab ca
  let W := (S.erase m).filter fun x=>f x=∅
  let P := (univ : Finset V)\S
  let w (x : V) := (f x).card
  let bin (x : V) : ℕ := if f x=∅ then 0 else 1
  let B := ∑ x∈S,bin x
  let L := ∑ x∈P,w x
  let M := ∑ x∈S,w x
  let z := bin m
  have Wmem (x : V) : x∈W ↔ x∈S ∧ x≠m ∧ f x=∅ := by
    simp [W,mem_erase,and_comm,and_left_comm,and_assoc]
  have hi (y : V) (ys : y∈S) :
      (W∩G.neighborFinset y).card≤2+(if y=m then 1 else 0) := by
    apply le_trans (card_le_card ?_) (degree y ys)
    intro x h
    obtain ⟨u,v⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨v,((Wmem x).mp u).1⟩
  have ho (y : V) (ys : y∉S) : (W∩G.neighborFinset y).card≤1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    obtain ⟨u1,u2⟩ := mem_inter.mp hu
    obtain ⟨v1,v2⟩ := mem_inter.mp hv
    exact outside_at_most_one acy HC ((mem u).mp ((Wmem u).mp u1).1)
      ((mem v).mp ((Wmem v).mp v1).1) (fun e=>ys ((mem y).mpr e))
      ((G.mem_neighborFinset y u).mp u2).symm ((G.mem_neighborFinset y v).mp v2).symm
  have sz : S.card=B+W.card+(1-z) := by
    have b : B=(S.filter fun x=>f x≠∅).card := by
      unfold B bin
      rw [card_filter]
      apply sum_congr rfl
      intro x _
      by_cases h : f x=∅ <;> simp [h]
    let E := S.filter fun x=>f x=∅
    have y : E.card+B=S.card := by
      rw [b,←card_union_of_disjoint]
      · congr 1
        ext t; by_cases q:f t=∅ <;> simp [E,q]
      · rw [Finset.disjoint_left]
        intro v hv hv'
        exact (mem_filter.mp hv').2 (mem_filter.mp hv).2
    have ww : W=E.erase m := by
      ext t
      simp [W,E,and_comm,and_left_comm,and_assoc]
    rw [ww]
    by_cases q : f m=∅
    · have hM : m∈E := mem_filter.mpr ⟨hm,q⟩
      rw [card_erase_of_mem hM]
      have h := card_pos.mpr ⟨m,hM⟩
      simp [z,bin,q]
      omega
    · have hM : m∉E := fun e=>q (mem_filter.mp e).2
      rw [erase_eq_of_notMem hM]
      simpa [z,bin,q,Nat.add_comm] using y.symm
  have total : (∑ x,w x)=M+L := by
    have f := sum_sdiff (f:=w) (show S⊆(univ : Finset V) from subset_univ _)
    change L+M=_ at f
    omega
  have binBound (x : V) : bin x≤w x := by
    by_cases h : f x=∅
    · simp [bin,h]
    · have p : 0<w x := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
      simpa [bin,h] using (Nat.succ_le_of_lt p)
  have Bbound : B≤M := sum_le_sum (fun x _=>binBound x)
  have wTop : w m≤k := by simpa [w] using (card_le_univ (f m))
  have wAt : w m≤k*z := by
    by_cases h : f m=∅
    · simp [w,z,bin,h]
    · simpa [z,bin,h] using wTop
  have demand (x : V) (hx : x∈W) : k≤∑ y∈G.neighborFinset x,w y :=
    color_mass G hf ((Wmem x).mp hx).2.2
  have WM : k*W.card≤2*M+w m+L := by
    have A := sum_le_sum (s:=W) demand
    simp only [sum_const,smul_eq_mul,Nat.mul_comm W.card k] at A
    exact A.trans (weighted_degree_cap G W S m hm hi ho w)
  have zmax : z≤1 := by unfold z bin; split <;> decide
  change _≤factorNum k*(∑ x,w x)
  rw [total]
  by_cases k1 : k=1
  · subst k
    simp [factorNum]
    omega
  by_cases k2 : k=2
  · subst k
    simp [factorNum]
    omega
  have large : 4≤k := by omega
  have base : factorNum k=2 := by simp [factorNum,k1,k2,neq]
  rw [base]
  let g (x : V) := if x∈S then w x-bin x else w x
  let E := M-B
  have em : M=B+E := by dsimp [E]; omega
  have gplus (x : V) : w x=g x+(if x∈S then bin x else 0) := by
    by_cases h : x∈S
    · simp only [g,if_pos h]
      have K := binBound x
      omega
    · simp [g,h]
  have sumE : ∑ x∈S,g x=E := by
    have es (x : V) (hx : x∈S) : w x=g x+bin x := by simpa only [if_pos hx] using gplus x
    have t : M=(∑ x∈S,g x)+B := by
      unfold M B
      rw [←sum_add_distrib]
      exact sum_congr rfl es
    omega
  have sumL : ∑ x∈P,g x=L := by
    unfold L
    apply sum_congr rfl
    intro x hx
    simp [g,(mem_sdiff.mp hx).2]
  have notebound (x : V) (hx : x∈W) : k-2≤∑ y∈G.neighborFinset x,g y := by
    have A := demand x hx
    simp_rw [gplus] at A
    rw [sum_add_distrib] at A
    have c0 : (∑ y∈G.neighborFinset x,if y∈S then bin y else 0)≤2 := by
      rw [←sum_filter]
      have Q : ∑ y∈(G.neighborFinset x).filter (·∈S),bin y ≤
          ∑ _y∈(G.neighborFinset x).filter (·∈S),(1:ℕ) := by
        apply sum_le_sum
        intro y _
        unfold bin
        split <;> decide
      have U : (G.neighborFinset x).filter (·∈S)=G.neighborFinset x∩S := by ext t; simp
      simp only [sum_const,smul_eq_mul,Nat.mul_one,U] at Q
      have data := (Wmem x).mp hx
      have cap : (G.neighborFinset x∩S).card≤2 := by simpa [data.2.1] using degree x data.1
      exact Q.trans cap
    omega
  have inequality : (k-2)*W.card≤2*E+g m+L := by
    have A := sum_le_sum (s:=W) notebound
    simp only [sum_const,smul_eq_mul,Nat.mul_comm W.card (k-2)] at A
    have C := weighted_degree_cap G W S m hm hi ho g
    rw [sumE,sumL] at C
    exact A.trans C
  have Z (h : z=0) : g m=0 := by
    have Q : f m=∅ := by by_contra e; simp [z,bin,e] at h
    simp [g,hm,w,bin,Q]
  have O (h : z=1) : g m≤k-1 := by
    change bin m=1 at h
    unfold g
    rw [if_pos hm,h]
    omega
  have cap : W.card≤E+L+z := by
    by_contra! h
    have A : 2*E≤(k-2)*E := Nat.mul_le_mul_right E (by omega)
    have C : L≤(k-2)*L := by simpa only [one_mul] using Nat.mul_le_mul_right L (show 1≤k-2 by omega)
    have F := Nat.mul_le_mul_left (k-2) (show E+L+(z+1)≤W.card by omega)
    rw [Nat.mul_add,Nat.mul_add] at F
    by_cases h0 : z=0
    · have e := Z h0
      rw [h0,zero_add,Nat.mul_one] at F
      omega
    · have h1 : z=1 := by omega
      have e := O h1
      rw [h1,show 1+1=2 from rfl,Nat.mul_comm (k-2) 2] at F
      omega
  omega

theorem upper_all_colors {k : ℕ} (hk : 0<k) (acy : G.IsAcyclic)
    {f : V→Finset (Fin k)} (hf : DegreeTwoRainbow.Rainbow G f) (a b c : V) :
    factorDen k*(G.dist a b+G.dist b c+G.dist c a)≤factorNum k*(∑ x,(f x).card) := by
  by_cases e : k=3
  · subst k
    simpa [factorDen,factorNum] using upper G acy hf a b c
  simp only [factorDen,if_neg e,one_mul]
  have run := fixed_component_factor G hk e acy hf
  by_cases ab : G.Reachable a b
  · by_cases ca : G.Reachable c a
    · exact run a b c ab ca
    · have bc : ¬G.Reachable b c := fun t=>ca (t.symm.trans ab.symm)
      have B := run a b a ab .rfl
      rw [dist_eq_zero_of_not_reachable bc,dist_eq_zero_of_not_reachable ca]
      omega
  · by_cases bc : G.Reachable b c
    · have ca : ¬G.Reachable c a := fun t=>ab (t.symm.trans bc.symm)
      have B := run b c b bc .rfl
      rw [dist_eq_zero_of_not_reachable ab,dist_eq_zero_of_not_reachable ca]
      omega
    · by_cases ca : G.Reachable c a
      · have B := run c a c ca .rfl
        rw [dist_eq_zero_of_not_reachable ab,dist_eq_zero_of_not_reachable bc]
        omega
      · simp [dist_eq_zero_of_not_reachable ab,dist_eq_zero_of_not_reachable bc,
          dist_eq_zero_of_not_reachable ca]

#print axioms upper_all_colors
end TreeTriameter.SetLabels
