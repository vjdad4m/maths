import ThreeSpan
import DegreeTwoRainbow

/-! The ordinary set-valued convention has a different optimal coefficient.
The two charges below separate counts of labels from counts of vertices. -/
namespace TreeTriameter.SetLabels
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem incidence (W : Finset V) (w : V→ℕ) :
    (∑ x∈W,∑ y∈G.neighborFinset x,w y) =
      ∑ y : V,(W∩G.neighborFinset y).card*w y := by
  classical
  have E (u : V) : (univ : Finset V).filter (G.Adj u)=G.neighborFinset u := by ext v; simp
  simp only [←E,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp_rw [show ∀ x : V,G.Adj x y ↔ G.Adj y x from fun x=>G.adj_comm x y]
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  congr 1
  apply congrArg Finset.card
  ext x
  simp [E]

private theorem weighted_degree_cap (W S : Finset V) (m : V) (hm : m∈S)
    (hi : ∀ y∈S,(W∩G.neighborFinset y).card≤2+(if y=m then 1 else 0))
    (ho : ∀ y∉S,(W∩G.neighborFinset y).card≤1) (w : V→ℕ) :
    (∑ x∈W,∑ y∈G.neighborFinset x,w y) ≤
      2*(∑ y∈S,w y)+w m+(∑ y∈((univ : Finset V)\S),w y) := by
  classical
  rw [incidence]
  let R := (univ : Finset V)\S
  have P (g : V→ℕ) : (∑ y∈R,g y)+(∑ y∈S,g y)=∑ y,g y :=
    sum_sdiff (subset_univ _)
  have BO : (∑ y∈R,(W∩G.neighborFinset y).card*w y)≤∑ y∈R,w y := by
    apply sum_le_sum
    intro y hy
    simpa using Nat.mul_le_mul_right (w y) (ho y (mem_sdiff.mp hy).2)
  have BI : (∑ y∈S,(W∩G.neighborFinset y).card*w y)≤2*(∑ y∈S,w y)+w m := by
    have H := sum_le_sum (s:=S) (fun y hy=>Nat.mul_le_mul_right (w y) (hi y hy))
    have L (y : V) : (2+(if y=m then 1 else 0))*w y=2*w y+(if y=m then w y else 0) := by
      by_cases e : y=m <;> simp [e,Nat.add_mul] <;> omega
    simp_rw [L] at H
    rw [sum_add_distrib,←mul_sum] at H
    have q : ∑ y∈S,(if y=m then w y else 0)=w m := by simp [hm]
    rwa [q] at H
  have E := P (fun y=>(W∩G.neighborFinset y).card*w y)
  change _≤2*(∑ y∈S,w y)+w m+(∑ y∈R,w y)
  omega

private theorem color_mass {f : V→Finset (Fin 3)} (hf : DegreeTwoRainbow.Rainbow G f)
    {x : V} (hx : f x=∅) : 3≤∑ y∈G.neighborFinset x,(f y).card := by
  classical
  let N := G.neighborFinset x
  have U : N.biUnion f=univ := by
    apply eq_univ_of_forall
    intro j
    obtain ⟨y,e,hy⟩ := hf x hx j
    exact mem_biUnion.mpr ⟨y,(G.mem_neighborFinset x y).mpr e,hy⟩
  have P := card_biUnion_le (s:=N) (t:=f)
  rwa [U,card_univ,Fintype.card_fin] at P

private theorem triple_connected (acy : G.IsAcyclic)
    {f : V→Finset (Fin 3)} (hf : DegreeTwoRainbow.Rainbow G f)
    (a b c : V) (ab : G.Reachable a b) (ca : G.Reachable c a) :
    3*(G.dist a b+G.dist b c+G.dist c a)≤8*(∑ x,(f x).card) := by
  classical
  obtain ⟨H,m,S,HC,mem,hm,degree,distance⟩ := span_budget acy a b c ab ca
  let W := (S.erase m).filter fun x=>f x=∅
  let P := (univ : Finset V)\S
  let w (x : V) := (f x).card
  let g (x : V) := if x∈S then (if 2≤w x then 1 else 0) else w x
  let bin (x : V) : ℕ := if f x=∅ then 0 else 1
  let B := ∑ x∈S,bin x
  let L := ∑ x∈P,w x
  let M := ∑ x∈S,w x
  let T := ∑ x∈S,g x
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
  have demand (x : V) (hx : x∈W) : 3≤∑ y∈G.neighborFinset x,w y :=
    color_mass G hf ((Wmem x).mp hx).2.2
  have marks (x : V) (hx : x∈W) : 1≤∑ y∈G.neighborFinset x,g y := by
    by_contra! h
    have Z : ∑ y∈G.neighborFinset x,g y=0 := by omega
    have each (y : V) (yn : y∈G.neighborFinset x) : g y=0 := by
      have l : g y≤∑ z∈G.neighborFinset x,g z :=
        single_le_sum (f:=g) (fun _ _=>Nat.zero_le _) yn
      omega
    have Wt (y : V) (yn : y∈G.neighborFinset x) : w y ≤ (if y∈S then 1 else 0) := by
      have e := each y yn
      by_cases ys : y∈S
      · rw [if_pos ys]
        have e0 : (if 2≤w y then 1 else 0) = 0 := by simpa only [g,if_pos ys] using e
        by_contra! h
        have h2 : 2≤w y := by omega
        rw [if_pos h2] at e0
        omega
      · simp [g,ys] at e ⊢
        omega
    have low := demand x hx
    have u := sum_le_sum (s:=G.neighborFinset x) Wt
    rw [←sum_filter] at u
    have U : (G.neighborFinset x).filter (·∈S)=G.neighborFinset x∩S := by ext t; simp
    rw [U] at u
    have e : (G.neighborFinset x∩S).card≤2 := by
      have q := (Wmem x).mp hx
      simpa [q.2.1] using degree x q.1
    simp at u
    omega
  have WM : 3*W.card≤2*M+w m+L := by
    have A := sum_le_sum (s:=W) demand
    simp only [sum_const,smul_eq_mul,Nat.mul_comm W.card 3] at A
    exact A.trans (weighted_degree_cap G W S m hm hi ho w)
  have WT : W.card≤2*T+g m+L := by
    have A := sum_le_sum (s:=W) marks
    simp only [sum_const,smul_eq_mul,Nat.mul_one] at A
    have C := weighted_degree_cap G W S m hm hi ho g
    have E : ∑ y∈P,g y=L := by
      unfold L
      apply sum_congr rfl
      intro y hy
      simp [g,(mem_sdiff.mp hy).2]
    rw [E] at C
    exact A.trans C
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
  have lumps : B+T≤M := by
    unfold B M T
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro x h
    by_cases e : f x=∅
    · simp [bin,w,g,h,e]
    · have o : 0<w x := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
      by_cases q : 2≤w x <;> simp [bin,g,h,e,q] <;> omega
  have gm : g m≤z := by
    by_cases e : f m=∅ <;> simp [g,z,bin,w,e,hm] <;> split <;> omega
  have wm : w m≤3*z := by
    by_cases e:f m=∅
    · simp [w,z,bin,e]
    · have h : w m≤3 := by simpa [w] using (card_le_univ (f m))
      simpa [z,bin,e] using h
  have zmax : z≤1 := by unfold z bin; split <;> decide
  have total : (∑ x,w x)=M+L := by
    have f := sum_sdiff (f:=w) (show S⊆(univ : Finset V) from subset_univ _)
    change L+M=_ at f
    omega
  let E := M-B
  have em : M=B+E := by dsimp [E]; omega
  have tE : T≤E := by dsimp [E]; omega
  change _≤8*(∑ x,w x)
  rw [total]
  by_cases less : 2*E≤B+L
  · omega
  · omega

theorem upper {f : V→Finset (Fin 3)} (acy : G.IsAcyclic)
    (hf : DegreeTwoRainbow.Rainbow G f) (a b c : V) :
    3*(G.dist a b+G.dist b c+G.dist c a)≤8*(∑ x,(f x).card) := by
  by_cases ab : G.Reachable a b
  · by_cases ca : G.Reachable c a
    · exact triple_connected G acy hf a b c ab ca
    · have bc : ¬G.Reachable b c := fun t=>ca (t.symm.trans ab.symm)
      have B := triple_connected G acy hf a b a ab .rfl
      rw [dist_eq_zero_of_not_reachable bc,dist_eq_zero_of_not_reachable ca]
      omega
  · by_cases bc : G.Reachable b c
    · have ca : ¬G.Reachable c a := fun t=>ab (t.symm.trans bc.symm)
      have B := triple_connected G acy hf b c b bc .rfl
      rw [dist_eq_zero_of_not_reachable ab,dist_eq_zero_of_not_reachable ca]
      omega
    · by_cases ca : G.Reachable c a
      · have B := triple_connected G acy hf c a c ca .rfl
        rw [dist_eq_zero_of_not_reachable ab,dist_eq_zero_of_not_reachable bc]
        omega
      · simp [dist_eq_zero_of_not_reachable ab,dist_eq_zero_of_not_reachable bc,
          dist_eq_zero_of_not_reachable ca]

#print axioms upper
end TreeTriameter.SetLabels
