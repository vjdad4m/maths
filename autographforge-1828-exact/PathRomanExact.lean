import PathMaximalSize

namespace PathRomanExact
open Finset SimpleGraph CompleteCycle ClawFreeTree
open private neighbors_cap from ExactPathTotal
open scoped BigOperators
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

private instance (n : ℕ) : DecidableRel (pathGraph n).Adj := fun a b=>
  decidable_of_iff (a.val+1=b.val ∨ b.val+1=a.val) pathGraph_adj.symm

private def code {n : ℕ} (v : Fin n) : Fin 3 :=
  if v.val%3=1 then 2 else if v.val+1=n ∧ v.val%3=0 then 1 else 0

private theorem valid (n : ℕ) : Roman (pathGraph n) code := by
  intro v h
  have z : v.val%3≠1 := by
    intro e
    have f : code v=2 := by simp [code,e]
    exact (by decide : (2:Fin 3)≠0) (f.symm.trans h)
  have d : v.val%3=0 ∨ v.val%3=2 := by omega
  rcases d with d|d
  · have l : v.val+1<n := by
      have p := v.isLt
      by_contra! e
      have q : v.val+1=n := by omega
      have f : code v=1 := by simp [code,d,q]
      exact (by decide : (1:Fin 3)≠0) (f.symm.trans h)
    let w : Fin n := ⟨v.val+1,l⟩
    have p : w.val%3=1 := by dsimp [w]; omega
    exact ⟨w,pathGraph_adj.mpr (.inl rfl),by simp [code,p]⟩
  · let w : Fin n := ⟨v.val-1,by have := v.isLt; omega⟩
    have pl : w.val+1=v.val := by dsimp [w]; omega
    have p : w.val%3=1 := by dsimp [w]; omega
    exact ⟨w,pathGraph_adj.mpr (.inr pl),by simp [code,p]⟩

private theorem count_twos (n : ℕ) :
    ((univ : Finset (Fin n)).filter (fun v=>v.val%3=1)).card=(n+1)/3 := by
  let T := (univ : Finset (Fin n)).filter (fun v=>v.val%3=1)
  let f (i : Fin ((n+1)/3)) : T :=
    ⟨⟨3*i.val+1,by have := i.isLt; omega⟩,mem_filter.mpr ⟨mem_univ _,by change (3*i.val+1)%3=1; omega⟩⟩
  have inj : Function.Injective f := by
    intro a b e
    have p : 3*a.val+1=3*b.val+1 := congrArg (fun x : T=>x.val.val) e
    exact Fin.ext (by omega)
  have surj : Function.Surjective f := by
    intro v
    have p := (mem_filter.mp v.prop).2
    have u := v.val.isLt
    let i : Fin ((n+1)/3) := ⟨v.val.val/3,by omega⟩
    refine ⟨i,Subtype.ext (Fin.ext ?_)⟩
    change 3*(v.val.val/3)+1=v.val.val
    omega
  exact (Fintype.card_coe _).symm.trans ((Fintype.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)).symm.trans
    (Fintype.card_fin _))

private theorem unit_count (n : ℕ) :
    ((univ : Finset (Fin n)).filter (fun v=>v.val+1=n ∧ v.val%3=0)).card ≤
      (if n%3=1 then 1 else 0) := by
  let U := (univ : Finset (Fin n)).filter (fun v=>v.val+1=n ∧ v.val%3=0)
  by_cases e : n%3=1
  · rw [if_pos e]
    by_contra! h
    obtain ⟨a,ma,b,mb,ab⟩ := one_lt_card.mp h
    have a₀ := (mem_filter.mp ma).2.1
    have b₀ := (mem_filter.mp mb).2.1
    exact ab (Fin.ext (by omega))
  · rw [if_neg e]
    apply le_of_eq
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro a ma
    obtain ⟨x,h⟩ := (mem_filter.mp ma).2
    exact e (by omega)

private theorem weight_at_most (n : ℕ) :
    (∑ v : Fin n, (code v).val)≤(2*n+2)/3 := by
  have split (v : Fin n) :
      (code v).val=(if v.val%3=1 then 2 else 0)+(if v.val+1=n ∧ v.val%3=0 then 1 else 0) := by
    by_cases p : v.val%3=1
    · have q : ¬(v.val+1=n ∧ v.val%3=0) := by omega
      simp [code,p,q]
    · by_cases q : v.val+1=n ∧ v.val%3=0 <;> simp [code,p,q]
  simp_rw [split]
  rw [sum_add_distrib,←sum_filter,←sum_filter,sum_const,sum_const,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,mul_one,count_twos]
  have h := unit_count n
  split at h <;> omega

theorem roman_exact_path (n : ℕ) : romanNumber (pathGraph n)=(2*n+2)/3 := by
  have e : romanNumber (pathGraph n)≤∑ v : Fin n,(code v).val :=
    Nat.sInf_le ⟨code,valid n,rfl⟩
  have q := roman_degree_two_lower (pathGraph n) neighbors_cap
  rw [Fintype.card_fin] at q
  exact le_antisymm (e.trans (weight_at_most n)) (by omega)

theorem roman_exact_iso {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (F : pathGraph n ≃g G) :
    romanNumber G=(2*n+2)/3 := by
  let f := fun v : V=>code (F.symm v)
  have rf : Roman G f := by
    intro v hv
    obtain ⟨u,vu,c⟩ := valid n _ hv
    have z := F.map_rel_iff.mpr vu
    exact ⟨F u,by simpa using z,by simpa [f] using c⟩
  have e : romanNumber G≤∑ v : V,(f v).val := Nat.sInf_le ⟨f,rf,rfl⟩
  have eq : (∑ v : V,(f v).val)=∑ v : Fin n,(code v).val :=
    Equiv.sum_comp F.symm.toEquiv (fun v=>(code v).val)
  have upper : romanNumber G≤(2*n+2)/3 := by
    rw [eq] at e
    exact e.trans (weight_at_most n)
  have d := roman_degree_two_lower G (fun v=>by
    obtain ⟨x,rfl⟩ := F.surjective v
    rw [F.degree_eq]
    exact neighbors_cap x)
  have card := Fintype.card_congr F.toEquiv
  rw [Fintype.card_fin] at card
  omega

#print axioms roman_exact_path
#print axioms roman_exact_iso
end PathRomanExact
