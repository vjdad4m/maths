import RainbowExtension
import Mathlib.Tactic.FinCases

namespace MaximumMatchingAugment.RainbowOrderExact
open SimpleGraph Finset
open RainbowExtension
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem degree_two_of_order (eq : RainbowExtension.rainbowNumber G 3=Fintype.card V) :
    ∀ v,G.degree v≤2 := by
  intro v
  by_contra! h
  obtain ⟨a,ma,b,mb,c,mc,ab,ac,bc⟩ := two_lt_card.mp
    (show 2<(G.neighborFinset v).card from h)
  have va := (G.mem_neighborFinset _ _).mp ma
  have vb := (G.mem_neighborFinset _ _).mp mb
  have vc := (G.mem_neighborFinset _ _).mp mc
  let r (x : V) : Option (Fin 3) :=
    if x=v then none else if x=b then some 1 else if x=c then some 2 else some 0
  have none_iff (x : V) : r x=none ↔ x=v := by
    constructor
    · intro h
      by_contra ne
      simp only [r,if_neg ne] at h
      by_cases xb : x=b <;> by_cases xc : x=c <;> simp [xb,xc,bc.symm] at h
    · rintro rfl
      simp [r]
  have R : Rainbow G r := by
    intro x h i
    have e := (none_iff x).mp h
    subst x
    fin_cases i
    · exact ⟨a,va,by simp [r,va.ne.symm,ab,ac]⟩
    · exact ⟨b,vb,by simp [r,vb.ne.symm]⟩
    · exact ⟨c,vc,by simp [r,vc.ne.symm,bc.symm]⟩
  have S : univ.filter (fun x=>r x≠none)=(univ:Finset V).erase v := by
    ext x
    simp [none_iff]
  have C : RainbowExtension.rainbowNumber G 3≤weight r :=
    Nat.sInf_le (s:={n | ∃ t : V→Option (Fin 3),Rainbow G t ∧ weight t=n}) ⟨r,R,rfl⟩
  rw [eq,weight,S,card_erase_of_mem (mem_univ _),card_univ] at C
  have n : 0<Fintype.card V := by
    let _ : Nonempty V := ⟨v⟩
    exact Fintype.card_pos
  omega

theorem k4free (cap : ∀ a,G.degree a≤2) : G.CliqueFree 4 := by
  intro K hk
  obtain ⟨x,hx⟩ := card_pos.mp (by rw [hk.card_eq]; decide)
  have s : K.erase x⊆G.neighborFinset x := by
    intro y hy
    obtain ⟨ne,hy⟩ := mem_erase.mp hy
    exact (G.mem_neighborFinset _ _).mpr (hk.isClique hx hy ne.symm)
  have b := card_le_card s
  rw [card_erase_of_mem hx,hk.card_eq,card_neighborFinset_eq_degree] at b
  have q := cap x
  omega

theorem clawfree (cap : ∀ a,G.degree a≤2) : RainbowExtension.ClawFree G := by
  intro x a b c xa xb xc ab ac bc
  have s : ({a,b,c}:Finset V)⊆G.neighborFinset x := by
    intro y hy
    rcases (show y=a ∨ y=b ∨ y=c by simpa using hy) with rfl|rfl|rfl
    · exact (G.mem_neighborFinset _ _).mpr xa
    · exact (G.mem_neighborFinset _ _).mpr xb
    · exact (G.mem_neighborFinset _ _).mpr xc
  have t := card_le_card s
  rw [card_insert_of_notMem (by simp [ab,ac]),card_pair bc,card_neighborFinset_eq_degree] at t
  have q := cap x
  omega

theorem rows5301_5302_5303_5308_5309_5310
    (eq : RainbowExtension.rainbowNumber G 3=Fintype.card V) :
    G.CliqueFree 4 ∧ RainbowExtension.ClawFree G ∧ (∀ a,G.degree a≤3) := by
  have cap := degree_two_of_order G eq
  exact ⟨k4free G cap,clawfree G cap,fun a=>(cap a).trans (by decide)⟩

#print axioms degree_two_of_order
#print axioms rows5301_5302_5303_5308_5309_5310
end MaximumMatchingAugment.RainbowOrderExact
