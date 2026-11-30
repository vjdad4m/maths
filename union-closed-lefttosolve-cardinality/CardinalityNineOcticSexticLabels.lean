import CardinalityNineBlockLabels
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.NineMask

/-- The first p points of the sextic and the first j points of its
three-point complement are the octic omission points. -/
def sixMarkedMask (p : ℕ) : ℕ := 2^p-1
def threeMarkedMask (j : ℕ) : ℕ := (2^j-1) <<< 6
def twoPartMark (p j : ℕ) : ℕ := sixMarkedMask p ||| threeMarkedMask j

def sexticLane (p j : ℕ) (i : Fin 4) : Finset (Fin 9) :=
  if i.val = 0 then bitset (sixMarkedMask p) else
  if i.val = 1 then bitset (63 ^^^ sixMarkedMask p) else
  if i.val = 2 then bitset (threeMarkedMask j) else bitset (448 ^^^ threeMarkedMask j)

theorem complement_mask_of_disjoint_or (a b : ℕ) (hU : a ||| b = 511)
    (h0 : a &&& b = 0) : b = 511 ^^^ a := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e₁ := congrArg (fun n : ℕ => n.testBit i) hU
  have e₂ := congrArg (fun n : ℕ => n.testBit i) h0
  rw [Nat.testBit_or] at e₁
  rw [Nat.testBit_and] at e₂
  rw [Nat.testBit_xor,← e₁]
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp [ha,hb] at e₁ e₂ ⊢

end UnionClosedBoundary.NineMask

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

set_option maxRecDepth 6000 in
/-- Mark every coatom omission point while keeping a distinguished six-set
in the same six-coordinate lane. The number of marked points in each
part determines the entire pattern of possible coatoms. -/
theorem encode_nine_sextic_markings
    (U S X : Finset V) (n9 : U.card = 9) (s6 : S.card = 6)
    (su : S ⊆ U) (xu : X ⊆ U) :
    ∃ enc : Finset V → ℕ,
      (∀ A, enc A < 512) ∧
      (∀ A ⊆ U, width (enc A) = A.card) ∧
      (∀ a < 512, ∃ A ⊆ U, enc A = a) ∧
      (∀ A B, enc (A ∪ B) = enc A ||| enc B) ∧
      (∀ A ⊆ U, ∀ B ⊆ U, enc A = enc B → A = B) ∧
      (∀ A B, enc (A ∩ B) = enc A &&& enc B) ∧
      enc S = 63 ∧ enc X = twoPartMark (S ∩ X).card ((U \ S) ∩ X).card := by
  classical
  let O := U \ S
  let p := (S ∩ X).card
  let j := (O ∩ X).card
  have cO : O.card = 3 := by rw [card_sdiff_of_subset su,n9,s6]
  have hp : p ≤ 6 := (card_le_card inter_subset_left).trans_eq s6
  have hj : j ≤ 3 := (card_le_card inter_subset_left).trans_eq cO
  let B (i : Fin 4) : Finset V :=
    if i.val = 0 then S ∩ X else if i.val = 1 then S \ X else if i.val = 2 then O ∩ X else O \ X
  have bu (i : Fin 4) : B i ⊆ U := by
    fin_cases i
    · exact inter_subset_left.trans su
    · exact sdiff_subset.trans su
    · exact inter_subset_left.trans (sdiff_subset : O ⊆ U)
    · exact sdiff_subset.trans (sdiff_subset : O ⊆ U)
  have bd (i k : Fin 4) (ne : i ≠ k) : Disjoint (B i) (B k) := by
    apply Finset.disjoint_left.mpr
    intro x xi xk
    fin_cases i <;> fin_cases k
    all_goals try exact ne rfl
    all_goals norm_num [B,O] at xi xk
    all_goals tauto
  have dl : ∀ p : Fin 7, ∀ j : Fin 4, ∀ i k : Fin 4, i ≠ k →
      Disjoint (sexticLane p.val j.val i) (sexticLane p.val j.val k) := by decide +kernel
  have sizes : ∀ p : Fin 7, ∀ j : Fin 4,
      (sexticLane p.val j.val 0).card = p.val ∧ (sexticLane p.val j.val 1).card = 6-p.val ∧
      (sexticLane p.val j.val 2).card = j.val ∧ (sexticLane p.val j.val 3).card = 3-j.val :=
    by decide +kernel
  obtain ⟨c0,c1,c2,c3⟩ := sizes ⟨p,by omega⟩ ⟨j,by omega⟩
  have bcs (i : Fin 4) : (B i).card = (sexticLane p j i).card := by
    fin_cases i
    · exact c0.symm
    · change (S \ X).card = (sexticLane p j 1).card
      rw [c1]
      have e : S \ X = S \ (S ∩ X) := by ext z; simp
      rw [e,card_sdiff_of_subset inter_subset_left,s6]
    · exact c2.symm
    · change (O \ X).card = (sexticLane p j 3).card
      rw [c3]
      have e : O \ X = O \ (O ∩ X) := by ext z; simp
      rw [e,card_sdiff_of_subset inter_subset_left,cO]
  obtain ⟨enc,lim,rank,surj,join,inj,int,mark,_⟩ :=
    encode_nine_mark_blocks U n9 B (sexticLane p j) bu bcs bd (dl ⟨p,by omega⟩ ⟨j,by omega⟩)
  have xx : X = (S ∩ X) ∪ (O ∩ X) := by
    ext z
    simp only [mem_union,mem_inter,O,mem_sdiff]
    exact ⟨fun h => by by_cases s : z ∈ S; exact Or.inl ⟨s,h⟩; exact Or.inr ⟨⟨xu h,s⟩,h⟩,
      fun h => h.elim And.right And.right⟩
  have ss : S = (S ∩ X) ∪ (S \ X) := by ext z; simp; tauto
  have scalar : ∀ p : Fin 7, ∀ j : Fin 4,
      bits (sexticLane p.val j.val 0) ||| bits (sexticLane p.val j.val 1) = 63 ∧
      bits (sexticLane p.val j.val 0) ||| bits (sexticLane p.val j.val 2) = twoPartMark p.val j.val :=
    by decide +kernel
  obtain ⟨ss',xx'⟩ := scalar ⟨p,by omega⟩ ⟨j,by omega⟩
  have ms0 : enc (S ∩ X) = bits (sexticLane p j 0) := mark (0 : Fin 4)
  have ms1 : enc (S \ X) = bits (sexticLane p j 1) := mark (1 : Fin 4)
  have ms2 : enc (O ∩ X) = bits (sexticLane p j 2) := mark (2 : Fin 4)
  refine ⟨enc,lim,rank,surj,join,inj,int,?_,?_⟩
  · rw [ss,join,ms0,ms1]
    exact ss'
  · conv_lhs => rw [xx]
    rw [join,ms0,ms2]
    exact xx'

#print axioms encode_nine_sextic_markings
end UnionClosedBoundary
