import DagBalanced

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails
open DagJointDegree DagJointDegreeRecover
open private checked_out_loss oriented_loopless from DagBalanced
open private oriented_of_wf from DagJointDegreeRecover
open scoped BigOperators

namespace DagJointSeparated
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def Candidate (i j a b : ℕ) : Prop :=
  (a=i ∧ b=j) ∨ (a=i+1 ∧ b=j) ∨ (a=i ∧ b=j+1)

def JointSeparated (G : Graph n) : Prop :=
  ∀ v w i j, Candidate i j (indeg G univ v) (outdeg G v) →
    Candidate i j (indeg G univ w) (outdeg G w) →
    indeg G univ v=indeg G univ w ∧ outdeg G v=outdeg G w

private theorem valid_candidate {G : Graph n} (o : Oriented G) {a p : Fin n} (ne : a≠p) :
    Candidate (indeg G (univ.erase p) a) (indeg (transpose G) (univ.erase p) a)
      (indeg G univ a) (outdeg G a) := by
  have g1 := checked_out_loss G ne
  have g2 := checked_out_loss (transpose G) ne
  change indeg G (univ.erase p) a+(if G p a then 1 else 0)=indeg G univ a at g2
  cases x : G a p <;> cases y : G p a
  all_goals try exact (o _ _ x y).elim
  all_goals simp [x,y] at g1 g2
  all_goals unfold Candidate
  · exact Or.inl ⟨g2.symm,g1.symm⟩
  · exact Or.inr (Or.inl ⟨g2.symm,g1.symm⟩)
  · exact Or.inr (Or.inr ⟨g2.symm,g1.symm⟩)

private theorem profile_witness {G H : Graph n}
    (prof : ∀ i j,joint G univ i j=joint H univ i j) (b : Fin n) :
    ∃ a,indeg G univ a=indeg H univ b ∧ outdeg G a=outdeg H b := by
  have pos : 0<joint H univ (indeg H univ b) (outdeg H b) :=
    card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩
  rw [←prof] at pos
  obtain ⟨a,h⟩ := card_pos.mp pos
  exact ⟨a,(mem_filter.mp h).2⟩

private theorem matched_arcs {G H : Graph n} (go : Oriented G) (ho : Oriented H)
    (sep : JointSeparated G) (prof : ∀ i j,joint G univ i j=joint H univ i j)
    {a p b q : Fin n} (ap : a≠p) (bq : b≠q)
    (di : indeg G (univ.erase p) a=indeg H (univ.erase q) b)
    (dout : indeg (transpose G) (univ.erase p) a=indeg (transpose H) (univ.erase q) b) :
    G a p=H b q ∧ G p a=H q b := by
  obtain ⟨w,hi,ho'⟩ := profile_witness prof b
  have v := valid_candidate go ap
  have u := valid_candidate ho bq
  rw [←di,←dout,←hi,←ho'] at u
  obtain ⟨i,j⟩ := sep a w _ _ v u
  rw [hi] at i
  rw [ho'] at j
  have g1 := checked_out_loss G ap
  have h1 := checked_out_loss H bq
  have g2 := checked_out_loss (transpose G) ap
  have h2 := checked_out_loss (transpose H) bq
  change indeg G (univ.erase p) a+(if G p a then 1 else 0)=indeg G univ a at g2
  change indeg H (univ.erase q) b+(if H q b then 1 else 0)=indeg H univ b at h2
  rw [di,i] at g2
  rw [dout,j] at g1
  constructor
  · cases x : G a p <;> cases y : H b q <;> simp_all
  · cases x : G p a <;> cases y : H q b <;> simp_all

/-- Nonoverlapping degree-pair deletion signatures suffice for reconstruction. -/
theorem reconstruct {G H : Graph (n+1)} (hn : 4≤n)
    (deck : SameDeck G H) (go : Oriented G) (no : NoUniversal G) (sep : JointSeparated G) : Iso G H := by
  have ho := DagBalanced.oriented_deck (by omega) deck go
  have prof := joint_reconstruction hn deck go ho no
  have gl := oriented_loopless go
  have hl := oriented_loopless ho
  obtain ⟨π,eq⟩ := deck
  let p : Fin (n+1) := 0
  let q := π p
  obtain ⟨σ,hσ⟩ := eq p
  let E : FIso G (univ.erase p) H (univ.erase q) := cardIso σ hσ
  let tE : FIso (transpose G) (univ.erase p) (transpose H) (univ.erase q) :=
    ⟨E.val,fun x y=>E.property y x⟩
  have restore (k : Fin n) :
      G (p.succAbove k) p=H (q.succAbove (σ k)) q ∧
      G p (p.succAbove k)=H q (q.succAbove (σ k)) := by
    have e := indeg_iso E (eraseEquiv p k)
    have f := indeg_iso tE (eraseEquiv p k)
    exact matched_arcs go ho sep prof (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)
      (by simpa [E,cardIso] using e) (by simpa [tE,E,cardIso] using f)
  let τ : Equiv.Perm (Fin (n+1)) := (finSuccEquiv' p).trans
    ((Equiv.optionCongr σ).trans (finSuccEquiv' q).symm)
  have h₀ : τ p=q := by simp [τ]
  have hs (j : Fin n) : τ (p.succAbove j)=q.succAbove (σ j) := by simp [τ]
  refine ⟨τ,?_⟩
  intro a b
  by_cases a0 : a=p <;> by_cases b0 : b=p
  · subst a; subst b
    rw [h₀,gl,hl]
  · subst a
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq b0
    rw [h₀,hs]
    exact (restore k).2
  · subst b
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq a0
    rw [hs,h₀]
    exact (restore k).1
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq a0
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq b0
    rw [hs,hs]
    exact hσ j k


theorem separated_by_imbalance {G : Graph n}
    (gap : ∀ v w, let x : ℤ := (outdeg G v : ℤ)-(indeg G univ v : ℤ)
                  let y : ℤ := (outdeg G w : ℤ)-(indeg G univ w : ℤ)
                  x=y ∨ x+3≤y ∨ y+3≤x) : JointSeparated G := by
  intro v w i j a b
  have g := gap v w
  unfold Candidate at a b
  rcases a with ⟨a₁,a₂⟩ | ⟨a₁,a₂⟩ | ⟨a₁,a₂⟩ <;>
  rcases b with ⟨b₁,b₂⟩ | ⟨b₁,b₂⟩ | ⟨b₁,b₂⟩ <;>
  dsimp at g <;> rw [a₁,a₂,b₁,b₂] at g ⊢ <;> omega


theorem reconstruct_dag {G H : Graph (n+1)} (hn : 4≤n) (deck : SameDeck G H)
    (wf : WellFounded (fun a b=>G a b=true)) (no : NoUniversal G)
    (sep : JointSeparated G) : Iso G H :=
  reconstruct hn deck (oriented_of_wf wf) no sep

theorem reconstruct_mod_three {G H : Graph (n+1)} (hn : 4≤n) (deck : SameDeck G H)
    (go : Oriented G) (no : NoUniversal G) (r : ℤ)
    (res : ∀ v, ((outdeg G v : ℤ)-(indeg G univ v : ℤ))%3=r) : Iso G H := by
  apply reconstruct hn deck go no
  apply separated_by_imbalance
  intro v w
  have h := (res v).trans (res w).symm
  omega

#print axioms reconstruct
#print axioms reconstruct_dag
#print axioms reconstruct_mod_three
#print axioms separated_by_imbalance
end DagJointSeparated
