import CardinalitySixDeepDeficit

namespace UnionClosedBoundary.FiniteMask
open Finset
open scoped symmDiff
set_option maxRecDepth 21000
set_option maxHeartbeats 8500000

def sixGapBasis (i : Fin 5) : Finset ℕ :=
  (range 32).filter (fun a => a.testBit i.val=false ∨ a∈sixUpperKnown)

def sixGapCost (i : Fin 5) (a : ℕ) : ℤ :=
  if a∈sixGapBasis i then -sixUpperScore i.val a else sixUpperScore i.val a

private theorem sixGap_base_score : ∀ i : Fin 5,
    (∑ a∈sixGapBasis i,sixUpperScore i.val a) = -93 := by decide +kernel

private theorem sixGap_base_known : ∀ i : Fin 5, ∀ a∈sixUpperKnown,
    a∈sixGapBasis i := by decide +kernel

private theorem sixGap_cost_limits : ∀ (i : Fin 5) (a : Fin 32), a.val∉sixUpperKnown →
    (7:ℤ)≤sixGapCost i a.val ∧ sixGapCost i a.val≤10 ∧
    ((a.val≠0 ∧ a.val≠2^i.val) → (8:ℤ)≤sixGapCost i a.val) := by
  decide +kernel

private theorem sum_box (S : Finset ℕ) (lim : ∀ a∈S,a<32) (w : ℕ→ℤ) :
    (∑ a∈range 32,if a∈S then w a else 0) = ∑ a∈S,w a := by
  classical
  rw [←sum_filter]
  have filt : (range 32).filter (fun a => a∈S)=S := by
    ext a
    simp only [mem_filter,mem_range]
    exact ⟨And.right,fun u => ⟨lim a u,u⟩⟩
  rw [filt]

private def otherAtom (i : Fin 5) (j : Fin 3) : ℕ :=
  2^(if j.val<i.val then j.val else j.val+1)

private def gapChoice (i : Fin 5) (j : Fin 3) (yes : Bool) : ℕ :=
  if yes then 2^i.val|||otherAtom i j else otherAtom i j

private theorem sixGap_atoms : ∀ (i : Fin 5) (j : Fin 3),
    otherAtom i j∈sixGapBasis i ∧ 2^i.val|||otherAtom i j∉sixGapBasis i ∧
    2^i.val∉sixGapBasis i := by decide +kernel

private theorem sixGap_choice_ne : ∀ (i : Fin 5) (j k : Fin 3), j≠k →
    ∀ a b : Bool, gapChoice i j a≠gapChoice i k b := by decide +kernel

private theorem sixGap_choice_not_marked : ∀ (i : Fin 5) (j : Fin 3) (a : Bool),
    gapChoice i j a≠2^i.val := by decide +kernel

/-- The short gap immediately above the near-extreme six-ten-set
bound: scores −72 and −71 are structurally impossible. -/
theorem sixUpper_score_gap (i : Fin 5) (S : Finset ℕ)
    (lim : ∀ a∈S,a<32) (known : ∀ a∈sixUpperKnown,a∈S)
    (hu : ∀ a∈S,∀ b∈S,a|||b∈S)
    (low : (∑ a∈S,sixUpperScore i.val a)≤ -71) :
    (∑ a∈S,sixUpperScore i.val a)≤ -73 := by
  classical
  let D := S ∆ sixGapBasis i
  let w := sixUpperScore i.val
  have bl (a : ℕ) (m : a∈sixGapBasis i) : a<32 := mem_range.mp (mem_filter.mp m).1
  have dl (a : ℕ) (m : a∈D) : a<32 :=
    (mem_symmDiff.mp m).elim (fun q => lim _ q.1) (fun q => bl _ q.1)
  have noKnown (a : ℕ) (m : a∈D) : a∉sixUpperKnown := by
    intro h
    have sb := sixGap_base_known i a h
    have ss := known a h
    exact (mem_symmDiff.mp m).elim (fun q => q.2 sb) (fun q => q.2 ss)
  have cost (a : ℕ) (m : a∈D) := sixGap_cost_limits i ⟨a,dl a m⟩ (noKnown a m)
  have pt (a : ℕ) :
      (if a∈D then sixGapCost i a else 0) =
      (if a∈S then w a else 0)-(if a∈sixGapBasis i then w a else 0) := by
    by_cases aS : a∈S <;> by_cases aB : a∈sixGapBasis i <;>
      simp [D,w,mem_symmDiff,sixGapCost,aS,aB]
  have gain :
      (∑ a∈range 32,if a∈D then sixGapCost i a else 0) =
      ∑ a∈range 32,((if a∈S then w a else 0)-(if a∈sixGapBasis i then w a else 0)) :=
    sum_congr rfl (fun a _ => pt a)
  rw [sum_sub_distrib,sum_box D dl,sum_box S lim,sum_box (sixGapBasis i) bl] at gain
  change (∑ a∈D,sixGapCost i a) = (∑ a∈S,sixUpperScore i.val a) -
    (∑ a∈sixGapBasis i,sixUpperScore i.val a) at gain
  rw [sixGap_base_score i] at gain
  have min7 : (7:ℤ)*D.card≤∑ a∈D,sixGapCost i a := by
    have h := sum_le_sum (fun a m => (cost a m).1)
    simpa only [sum_const,nsmul_eq_mul,mul_comm] using h
  have cap : D.card≤3 := by omega
  have noMarked : 2^i.val∉S := by
    intro inS
    let f (j : Fin 3) := gapChoice i j (decide (otherAtom i j∈S))
    let T := univ.image f
    have inj : Function.Injective f := by
      intro j k eq
      by_contra ne
      exact sixGap_choice_ne i j k ne _ _ eq
    have tc : T.card=3 := by rw [show T=univ.image f by rfl,card_image_of_injective _ inj]; simp
    have nT : 2^i.val∉T := by
      intro h
      obtain ⟨j,_,eq⟩ := mem_image.mp h
      exact sixGap_choice_not_marked i j _ eq
    have mD : 2^i.val∈D := mem_symmDiff.mpr (Or.inl ⟨inS,(sixGap_atoms i 0).2.2⟩)
    have Tsub : T⊆D := by
      intro a aT
      obtain ⟨j,_,rfl⟩ := mem_image.mp aT
      obtain ⟨base,out,_⟩ := sixGap_atoms i j
      by_cases h : otherAtom i j∈S
      · have yes := hu _ inS _ h
        exact mem_symmDiff.mpr (Or.inl ⟨by simpa [f,gapChoice,h] using yes,by simpa [f,gapChoice,h] using out⟩)
      · exact mem_symmDiff.mpr (Or.inr ⟨by simpa [f,gapChoice,h] using base,by simp [f,gapChoice,h]⟩)
    have inserted : insert (2^i.val) T⊆D := by
      intro a h
      exact (mem_insert.mp h).elim (fun q => q.symm ▸ mD) (fun q => Tsub q)
    have h := card_le_card inserted
    rw [card_insert_of_notMem nT,tc] at h
    omega
  have notDelta : 2^i.val∉D := by
    intro h
    rcases mem_symmDiff.mp h with q|q
    · exact noMarked q.1
    · exact (sixGap_atoms i 0).2.2 q.1
  have ordinary (a : ℕ) (m : a∈D) (a0 : a≠0) : (8:ℤ)≤sixGapCost i a :=
    (cost a m).2.2 ⟨a0,fun eq => notDelta (eq ▸ m)⟩
  have min8 : (8:ℤ)*D.card-1≤∑ a∈D,sixGapCost i a := by
    by_cases z : 0∈D
    · have h : (8:ℤ)*(D.erase 0).card≤∑ a∈D.erase 0,sixGapCost i a := by
        have b := sum_le_sum (fun a m => ordinary a (mem_erase.mp m).2 (mem_erase.mp m).1)
        simpa only [sum_const,nsmul_eq_mul,mul_comm] using b
      rw [←sum_erase_add _ _ z]
      have k := card_erase_of_mem z
      have lo : (7:ℤ)≤sixGapCost i 0 := (cost 0 z).1
      have pos : 0<D.card := card_pos.mpr ⟨0,z⟩
      omega
    · have h : (8:ℤ)*D.card≤∑ a∈D,sixGapCost i a := by
        have b := sum_le_sum (fun a m => ordinary a m (fun eq => z (eq ▸ m)))
        simpa only [sum_const,nsmul_eq_mul,mul_comm] using b
      omega
  have cap2 : D.card≤2 := by omega
  have top10 : (∑ a∈D,sixGapCost i a)≤10*(D.card:ℤ) := by
    have h := sum_le_sum (fun a m => (cost a m).2.1)
    simpa only [sum_const,nsmul_eq_mul,mul_comm] using h
  omega

#print axioms sixUpper_score_gap
end UnionClosedBoundary.FiniteMask
