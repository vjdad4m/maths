import DagTreeParentEncoding
import DagEightDenseSound

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagArcCount DagKelly
open DagTreeParentEncoding DagEightDense DagJointDegree
open private oriented_of_wf from DagJointDegreeRecover

namespace DagEightTree
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

def parentsAt (k : Fin 5040) (v : Fin 8) : Fin 8 :=
  ⟨if v=2 then (k.val/2520)%2
   else if v=3 then (k.val/840)%3
   else if v=4 then (k.val/210)%4
   else if v=5 then (k.val/42)%5
   else if v=6 then (k.val/7)%6
   else if v=7 then k.val%7
   else 0,by split <;> (try omega); split <;> (try omega); split <;> (try omega)
             split <;> (try omega); split <;> (try omega); split <;> omega⟩

theorem parents_coverage (p : Fin 8→Fin 8) (h : ∀ v≠0,p v<v) :
    ∃ k : Fin 5040,∀ v≠0,parentsAt k v=p v := by
  have h1 : (p 1).val<1 := h 1 (by decide)
  have h2 : (p 2).val<2 := h 2 (by decide)
  have h3 : (p 3).val<3 := h 3 (by decide)
  have h4 : (p 4).val<4 := h 4 (by decide)
  have h5 : (p 5).val<5 := h 5 (by decide)
  have h6 : (p 6).val<6 := h 6 (by decide)
  have h7 : (p 7).val<7 := h 7 (by decide)
  let x := 2520*(p 2).val+840*(p 3).val+210*(p 4).val+42*(p 5).val+7*(p 6).val+(p 7).val
  let k : Fin 5040 := ⟨x,by dsimp [x]; omega⟩
  refine ⟨k,fun i hi=>?_⟩
  fin_cases i
  · exact (hi rfl).elim
  all_goals
    apply Fin.ext
    simp [parentsAt,k,x] <;> omega

def pAdj {n : ℕ} (p : Fin (n+1)→Fin (n+1)) (a b : Fin (n+1)) : Prop :=
  (a<b ∧ p b=a) ∨ (b<a ∧ p a=b)
instance {n : ℕ} (p : Fin (n+1)→Fin (n+1)) (a b : Fin (n+1)) :
    Decidable (pAdj p a b) := by unfold pAdj; infer_instance

theorem weak_treeCode {n : ℕ} (p : Fin (n+1)→Fin (n+1)) (dir : Fin (n+1)→Bool)
    (ear : ∀ v≠0,p v<v) (a b : Fin (n+1)) : (weakSimple (treeCode p dir)).Adj a b ↔ pAdj p a b := by
  change (a≠b ∧ (decide ((a,b)∈treeArcs p dir)=true ∨
    decide ((b,a)∈treeArcs p dir)=true)) ↔ pAdj p a b
  simp only [decide_eq_true_eq]
  have letIn {u v : Fin (n+1)} (hit : (u,v)∈treeArcs p dir) : pAdj p u v := by
    obtain ⟨x,xp,e⟩ := mem_image.mp hit
    have lt := ear x (mem_erase.mp xp).1
    unfold arrow at e
    split at e
    · obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp e
      exact Or.inl ⟨lt,rfl⟩
    · obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp e
      exact Or.inr ⟨lt,rfl⟩
  constructor
  · rintro ⟨_,h|h⟩
    · exact letIn h
    · exact (letIn h).symm
  · rintro H
    rcases H with ⟨ab,pb⟩|⟨ba,pa⟩
    · have nb : b≠0 := fun e=> (not_lt_of_ge (Fin.zero_le a)) (e ▸ ab)
      refine ⟨ab.ne,?_⟩
      cases h : dir b
      · exact Or.inr (mem_image.mpr ⟨b,mem_erase.mpr ⟨nb,mem_univ b⟩,by simp [arrow,h,pb]⟩)
      · exact Or.inl (mem_image.mpr ⟨b,mem_erase.mpr ⟨nb,mem_univ b⟩,by simp [arrow,h,pb]⟩)
    · have na : a≠0 := fun e=> (not_lt_of_ge (Fin.zero_le b)) (e ▸ ba)
      refine ⟨ba.ne.symm,?_⟩
      cases h : dir a
      · exact Or.inl (mem_image.mpr ⟨a,mem_erase.mpr ⟨na,mem_univ a⟩,by simp [arrow,h,pa]⟩)
      · exact Or.inr (mem_image.mpr ⟨a,mem_erase.mpr ⟨na,mem_univ a⟩,by simp [arrow,h,pa]⟩)

def edgeSetAdj (edges : Fin 7→Fin 8×Fin 8) (a b : Fin 8) : Prop :=
  ∃ e,edges e=(a,b) ∨ edges e=(b,a)
instance (edges : Fin 7→Fin 8×Fin 8) (a b : Fin 8) : Decidable (edgeSetAdj edges a b) := by
  unfold edgeSetAdj
  infer_instance

def orientedCode (edges : Fin 7→Fin 8×Fin 8) (flip : Fin 7→Bool) : Graph 8 := fun a b=>
  decide (∃ e,(flip e=false ∧ edges e=(a,b)) ∨ (flip e=true ∧ edges e=(b,a)))

private def bitEncode (f : Fin 7→Bool) : ℕ :=
  (if f 0 then 1 else 0)+(if f 1 then 2 else 0)+(if f 2 then 4 else 0)+
  (if f 3 then 8 else 0)+(if f 4 then 16 else 0)+(if f 5 then 32 else 0)+
  (if f 6 then 64 else 0)

private theorem bits_checked : ∀ f : Fin 7→Bool,bitEncode f<128 ∧
    ∀ i : Fin 7,(bitEncode f).testBit i.val=f i := by decide +kernel

theorem bool_coverage (f : Fin 7→Bool) : ∃ k : Fin 128,∀ i : Fin 7,k.val.testBit i.val=f i :=
  ⟨⟨bitEncode f,(bits_checked f).1⟩,(bits_checked f).2⟩

theorem orientation_from_shadow {G : Graph 8} (o : Oriented G)
    (edges : Fin 7→Fin 8×Fin 8) (sorted : ∀ i,(edges i).1<(edges i).2)
    (sameShadow : ∀ a b,(weakSimple G).Adj a b ↔ edgeSetAdj edges a b) :
    ∃ d : Fin 128,G=orientedCode edges (fun i=>d.val.testBit i.val) := by
  let f (i : Fin 7) := G (edges i).2 (edges i).1
  obtain ⟨d,e⟩ := bool_coverage f
  refine ⟨d,?_⟩
  funext a b
  apply Bool.eq_iff_iff.mpr
  rw [orientedCode,decide_eq_true_eq]
  constructor
  · intro g
    have h : (weakSimple G).Adj a b := ⟨fun ab=>o _ _ g (ab ▸ g),Or.inl g⟩
    obtain ⟨j,pat|pat⟩ := (sameShadow a b).mp h
    · refine ⟨j,Or.inl ⟨?_,pat⟩⟩
      rw [e]
      change G (edges j).2 (edges j).1=false
      rw [pat]
      exact Bool.eq_false_iff.mpr (o _ _ g)
    · refine ⟨j,Or.inr ⟨?_,pat⟩⟩
      rw [e]
      change G (edges j).2 (edges j).1=true
      simpa only [pat] using g
  · rintro ⟨j,⟨notRev,pat⟩|⟨rev,pat⟩⟩
    · have A := sorted j
      rw [pat] at A
      have h := (sameShadow a b).mpr ⟨j,Or.inl pat⟩
      have z := (e j).symm.trans notRev
      change G (edges j).2 (edges j).1=false at z
      rw [pat] at z
      exact h.2.resolve_right (by rw [z]; decide)
    · have z := (e j).symm.trans rev
      change G (edges j).2 (edges j).1=true at z
      simpa only [pat] using z

#print axioms parents_coverage
#print axioms weak_treeCode
#print axioms orientation_from_shadow
end DagEightTree
