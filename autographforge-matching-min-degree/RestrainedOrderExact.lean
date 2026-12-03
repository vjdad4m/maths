import RestrainedOrderBasis
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.EquivFin

namespace MaximumMatchingAugment.RestrainedOrderExact
open SimpleGraph Finset
open NonplanarRestrainedOrder (Restrained number)
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def EndsInLeaf : Prop := ∀ a b,G.Adj a b → G.degree a≤1 ∨ G.degree b≤1

private theorem two_degree {a b c : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : b≠c) :
    2≤G.degree a := by
  have B : ({b,c}:Finset V)⊆G.neighborFinset a :=
    insert_subset ((G.mem_neighborFinset _ _).mpr ab)
      (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr ac))
  have h := card_le_card B
  rwa [card_pair bc,card_neighborFinset_eq_degree] at h

private theorem other_neighbor {a b : V} (e : G.Adj a b) (h : 2≤G.degree a) :
    ∃ c,G.Adj a c ∧ c≠a ∧ c≠b := by
  have er : ((G.neighborFinset a).erase b).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr e),card_neighborFinset_eq_degree]
    omega
  obtain ⟨c,cm⟩ := er
  have ⟨ne,cm⟩ := mem_erase.mp cm
  have ac := (G.mem_neighborFinset _ _).mp cm
  exact ⟨c,ac,ac.ne.symm,ne⟩

private theorem only_contact {a b : V} (cap : G.degree a≤1)
    (ab : G.Adj a b) : ∀ c,G.Adj a c → c=b := by
  intro c ac
  by_contra ne
  have q := two_degree G ab ac (Ne.symm ne)
  omega

theorem order_iff : number G=Fintype.card V ↔ EndsInLeaf G := by
  classical
  constructor
  · intro eq a b ab
    by_contra! h
    obtain ⟨x,ax,xa,xb⟩ := other_neighbor G ab (by omega)
    obtain ⟨y,by',yb,ya⟩ := other_neighbor G ab.symm (by omega)
    let D := (univ : Finset V)\{a,b}
    have dm (x : V) : x∈D ↔ x≠a ∧ x≠b := by simp [D]
    have off (x : V) : x∉D ↔ x=a ∨ x=b := by rw [dm]; tauto
    have R : Restrained G D := by
      intro v vn
      rcases (off v).mp vn with rfl|rfl
      · exact ⟨⟨x,(dm x).mpr ⟨xa,xb⟩,ax⟩,⟨b,(off b).mpr (.inr rfl),ab⟩⟩
      · exact ⟨⟨y,(dm y).mpr ⟨ya,yb⟩,by'⟩,⟨a,(off a).mpr (.inl rfl),ab.symm⟩⟩
    have le : number G≤D.card :=
      Nat.sInf_le (s:={n | ∃ D : Finset V,D.card=n ∧ Restrained G D}) ⟨D,rfl,R⟩
    have ex : 0<Fintype.card V := by exact card_pos.mpr ⟨a,mem_univ _⟩
    rw [eq,show D.card=Fintype.card V-2 by
      unfold D; rw [card_sdiff_of_subset (subset_univ _),card_univ,card_pair ab.ne]] at le
    omega
  · intro h
    let Q : Set ℕ := {n | ∃ D : Finset V,D.card=n ∧ Restrained G D}
    have eq : Q.Nonempty := ⟨_,univ,rfl,by intro v he; exact (he (mem_univ _)).elim⟩
    obtain ⟨D,d,OK⟩ := Nat.sInf_mem (s:=Q) eq
    have all : D=univ := by
      apply eq_univ_of_forall
      intro a
      by_contra off
      obtain ⟨⟨x,xp,ax⟩,⟨b,bp,ab⟩⟩ := OK a off
      obtain ⟨⟨y,yp,by'⟩,_⟩ := OK b bp
      have A := two_degree G ax ab (fun eq=>bp (eq ▸ xp))
      have B := two_degree G by' ab.symm (fun eq=>off (eq ▸ yp))
      rcases h a b ab with l|l <;> omega
    rw [all,card_univ] at d
    exact d.symm

theorem triangle_free (leaf : EndsInLeaf G) : ∀ a b c,G.Adj a b → G.Adj a c → ¬G.Adj b c := by
  intro a b c ab ac bc
  have A := two_degree G ab ac bc.ne
  have B := two_degree G ab.symm bc ac.ne
  rcases leaf a b ab with q|q <;> omega

theorem cograph (leaf : EndsInLeaf G) :
    ¬∃ f : Fin 4 ↪ V,∀ a b,G.Adj (f a) (f b) ↔ (pathGraph 4).Adj a b := by
  rintro ⟨f,iso⟩
  have e01 := (iso 0 1).mpr (by rw [pathGraph_adj]; decide)
  have e12 := (iso 1 2).mpr (by rw [pathGraph_adj]; decide)
  have e23 := (iso 2 3).mpr (by rw [pathGraph_adj]; decide)
  have u := two_degree G e01.symm e12 (f.injective.ne (by decide : (0:Fin 4)≠2))
  have v := two_degree G e12.symm e23 (f.injective.ne (by decide : (1:Fin 4)≠3))
  rcases leaf _ _ e12 with l|l <;> omega

theorem k4free (leaf : EndsInLeaf G) : G.CliqueFree 4 := by
  intro S c
  obtain ⟨a,ma,b,mb,d,md,ab,ad,bd⟩ := two_lt_card.mp (by rw [c.card_eq]; decide)
  exact triangle_free G leaf a b d (c.isClique ma mb ab) (c.isClique ma md ad) (c.isClique mb md bd)

theorem bipartite (leaf : EndsInLeaf G) : G.Colorable 2 := by
  classical
  let k := Fintype.equivFin V
  let color (a : V) : Fin 2 := if 1<G.degree a ∨
      (∃ b,G.Adj a b ∧ G.degree b≤1 ∧ k a<k b) then 1 else 0
  refine ⟨Coloring.mk color ?_⟩
  have unequal {a b : V} (e : G.Adj a b) (less : k a<k b) : color a≠color b := by
    have no_b (b_low : G.degree b≤1) : ¬∃ c,G.Adj b c ∧ G.degree c≤1 ∧ k b<k c := by
      rintro ⟨c,bc,_,cb⟩
      have eq := only_contact G b_low e.symm c bc
      exact (not_lt_of_ge less.le) (eq ▸ cb)
    by_cases b_low : G.degree b≤1
    · have a_yes : 1<G.degree a ∨ (∃ c,G.Adj a c ∧ G.degree c≤1 ∧ k a<k c) :=
        .inr ⟨b,e,b_low,less⟩
      have b_no : ¬(1<G.degree b ∨ (∃ c,G.Adj b c ∧ G.degree c≤1 ∧ k b<k c)) :=
        fun h=>h.elim (not_lt_of_ge b_low) (no_b b_low)
      simp [color,a_yes,b_no]
    · have a_low := (leaf a b e).resolve_right b_low
      have a_no : ¬(1<G.degree a ∨ (∃ c,G.Adj a c ∧ G.degree c≤1 ∧ k a<k c)) := by
        rintro (ha|⟨c,ac,dc,_⟩)
        · exact not_lt_of_ge a_low ha
        · exact b_low ((only_contact G a_low e c ac) ▸ dc)
      have b_yes : 1<G.degree b ∨ (∃ c,G.Adj b c ∧ G.degree c≤1 ∧ k b<k c) :=
        .inl (by omega)
      simp [color,a_no,b_yes]
  intro a b e
  rcases lt_or_gt_of_ne (k.injective.ne e.ne) with l|l
  · exact unequal e l
  · exact (unequal e.symm l).symm

#print axioms order_iff
#print axioms triangle_free
#print axioms cograph
#print axioms k4free
#print axioms bipartite
end MaximumMatchingAugment.RestrainedOrderExact
