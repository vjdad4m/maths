import DoubleRomanPathRigidity

open Finset SimpleGraph DoubleRomanCharge DoubleRomanPathRigidity
open RomanDiameter (DoubleRoman doubleRomanNumber)
open private count_twos unit_count from PathRomanExact
open private neighbors_cap from ExactPathTotal
open scoped BigOperators

namespace DoubleRomanPathExact
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

private instance (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun a b=>decidable_of_iff (a.val+1=b.val ∨ b.val+1=a.val) pathGraph_adj.symm

def periodic {n : ℕ} (v : Fin n) : ℕ :=
  if v.val%3=1 then 3 else if v.val+1=n ∧ v.val%3=0 then 2 else 0

theorem periodically_valid (n : ℕ) : DoubleRoman (pathGraph n) periodic := by
  refine ⟨?_,?_,?_⟩
  · intro v
    by_cases a : v.val%3=1 <;> by_cases b : v.val+1=n ∧ v.val%3=0 <;> simp [periodic,a,b]
  · intro v z
    left
    have no1 : v.val%3≠1 := by intro h; simp [periodic,h] at z
    have r : v.val%3=0 ∨ v.val%3=2 := by omega
    rcases r with r|r
    · have l : v.val+1<n := by
        have q := v.isLt
        by_contra! b
        have e : v.val+1=n := by omega
        simp [periodic,r,e] at z
      let u : Fin n := ⟨v.val+1,l⟩
      have j : u.val%3=1 := by dsimp [u]; omega
      exact ⟨u,pathGraph_adj.mpr (.inr rfl),by simp [periodic,j]⟩
    · let u : Fin n := ⟨v.val-1,by have := v.isLt; omega⟩
      have e : u.val+1=v.val := by dsimp [u]; omega
      have j : u.val%3=1 := by dsimp [u]; omega
      exact ⟨u,pathGraph_adj.mpr (.inl e),by simp [periodic,j]⟩
  · intro v h
    by_cases a : v.val%3=1 <;> by_cases b : v.val+1=n ∧ v.val%3=0 <;> simp [periodic,a,b] at h

theorem periodic_weight (n : ℕ) :
    (∑ v : Fin n,periodic v)≤n+(if n%3=0 then 0 else 1) := by
  have split (v : Fin n) :
      periodic v=(if v.val%3=1 then 3 else 0)+(if v.val+1=n ∧ v.val%3=0 then 2 else 0) := by
    by_cases p : v.val%3=1
    · have q : ¬(v.val+1=n ∧ v.val%3=0) := by omega
      simp [periodic,p,q]
    · by_cases q : v.val+1=n ∧ v.val%3=0 <;> simp [periodic,p,q]
  simp_rw [split]
  rw [sum_add_distrib,←sum_filter,←sum_filter,sum_const,sum_const,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,count_twos]
  let z := ((univ : Finset (Fin n)).filter (fun v=>v.val+1=n ∧ v.val%3=0)).card
  have h : z≤(if n%3=1 then 1 else 0) := unit_count n
  change ((n+1)/3)*3+z*2≤n+(if n%3=0 then 0 else 1)
  have t : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases t with e|e|e <;> norm_num [e] at h ⊢ <;> omega

theorem exact (n : ℕ) (hn : 2≤n) :
    doubleRomanNumber (pathGraph n)=n+(if n%3=0 then 0 else 1) := by
  let S := {m : ℕ | ∃ f : Fin n→ℕ,(∑ v,f v)=m ∧ DoubleRoman (pathGraph n) f}
  have hw : (∑ v : Fin n,periodic v)∈S := ⟨periodic,rfl,periodically_valid n⟩
  obtain ⟨f,fc,df⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_,hw⟩)
  change (∑ v,f v)=doubleRomanNumber (pathGraph n) at fc
  have lb := weight_lower (pathGraph n) neighbors_cap df
  rw [Fintype.card_fin] at lb
  have uu : doubleRomanNumber (pathGraph n)≤∑ v : Fin n,periodic v := Nat.sInf_le hw
  apply le_antisymm (uu.trans (periodic_weight n))
  by_cases e : n%3=0
  · simpa [e,fc] using lb
  · rw [if_neg e]
    by_contra! z
    have q : (∑ v,f v)=n := by omega
    exact e (equality_pattern hn df q).1

private theorem iso_doubleRoman {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (F : G ≃g H) {f : V→ℕ} (h : DoubleRoman G f) : DoubleRoman H (f ∘ F.symm) := by
  refine ⟨fun v=>h.1 (F.symm v),?_,?_⟩
  · intro v hv
    rcases h.2.1 (F.symm v) hv with ⟨u,uv,hu⟩|⟨a,b,ab,av,bv,ha,hb⟩
    · left
      refine ⟨F u,?_,?_⟩
      · have lab := F.map_rel_iff.mpr uv
        have eq : F (F.symm v)=v := F.toEquiv.apply_symm_apply v
        rwa [eq] at lab
      · simpa only [Function.comp_apply,F.symm_apply_apply] using hu
    · right
      have eq : F (F.symm v)=v := F.toEquiv.apply_symm_apply v
      have aa := F.map_rel_iff.mpr av
      have bb := F.map_rel_iff.mpr bv
      rw [eq] at aa bb
      exact ⟨F a,F b,fun e=>ab (F.injective e),aa,bb,
        by simpa only [Function.comp_apply,F.symm_apply_apply] using ha,
        by simpa only [Function.comp_apply,F.symm_apply_apply] using hb⟩
  · intro v hv
    obtain ⟨u,uv,hu⟩ := h.2.2 (F.symm v) hv
    have lab := F.map_rel_iff.mpr uv
    have eq : F (F.symm v)=v := F.toEquiv.apply_symm_apply v
    rw [eq] at lab
    exact ⟨F u,lab,by simpa only [Function.comp_apply,F.symm_apply_apply] using hu⟩

theorem number_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (F : G ≃g H) :
    doubleRomanNumber G=doubleRomanNumber H := by
  unfold doubleRomanNumber
  congr 1
  ext m
  constructor
  · rintro ⟨f,fc,dr⟩
    exact ⟨f ∘ F.symm,(Equiv.sum_comp F.symm.toEquiv f).trans fc,iso_doubleRoman F dr⟩
  · rintro ⟨f,fc,dr⟩
    exact ⟨f ∘ F,(Equiv.sum_comp F.toEquiv f).trans fc,iso_doubleRoman F.symm dr⟩

#print axioms exact
#print axioms number_iso
end DoubleRomanPathExact
