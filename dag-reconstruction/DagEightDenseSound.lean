import DagEightDenseBase

open Finset DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagArcCount

namespace DagEightDense
set_option linter.unusedSimpArgs false

def lLabel (code : ℕ) : Fin 29 := ⟨(code%32)%29,by omega⟩
def mLabel (code : ℕ) : Fin 29 := ⟨((code/32)%32)%29,by omega⟩
def rLabel (code : ℕ) : Fin 29 := ⟨(code/1024)%29,by omega⟩

def graphOfCode (code : ℕ) : Graph 8 := ofMissing (lLabel code) (mLabel code) (rLabel code)
def mapAt (code : ℕ) (i : Fin 8) : Fin 8 := ⟨(code / 8^i.val)%8,by omega⟩

def Verify (lookup : ℕ→ℕ) (a b c : Fin 29) (w : ℕ) : Prop :=
  (∀ i j : Fin 8,mapAt w i=mapAt w j → i=j) ∧
  ∀ i j : Fin 8,ofMissing a b c i j=
    graphOfCode (lookup (key (ofMissing a b c))) (mapAt w i) (mapAt w j)

instance (lookup : ℕ→ℕ) (a b c : Fin 29) (w : ℕ) :
    Decidable (Verify lookup a b c w) := by
  unfold Verify
  infer_instance

private theorem certificate_sound {lookup : ℕ→ℕ} {a b c : Fin 29} {w : ℕ}
    (checked : Verify lookup a b c w) :
    Iso (ofMissing a b c) (graphOfCode (lookup (key (ofMissing a b c)))) := by
  obtain ⟨u,h⟩ := checked
  let e := Equiv.ofBijective (mapAt w) (Finite.injective_iff_bijective.mp u)
  exact ⟨e,fun i j=>h i j⟩

private theorem sort_missing (a b c : Fin 29) :
    ∃ a' b' c',a'≤b' ∧ b'≤c' ∧ ofMissing a b c=ofMissing a' b' c' := by
  by_cases ab : a≤b
  · by_cases bc : b≤c
    · exact ⟨a,b,c,ab,bc,rfl⟩
    · by_cases ac : a≤c
      · exact ⟨a,c,b,ac,le_of_not_ge bc,by
          funext i j; simp [ofMissing,and_assoc,and_left_comm,and_comm]⟩
      · exact ⟨c,a,b,le_of_not_ge ac,ab,by
          funext i j; simp [ofMissing,and_assoc,and_left_comm,and_comm]⟩
  · by_cases ac : a≤c
    · exact ⟨b,a,c,le_of_not_ge ab,ac,by
        funext i j; simp [ofMissing,and_assoc,and_left_comm,and_comm]⟩
    · by_cases bc : b≤c
      · exact ⟨b,c,a,bc,le_of_not_ge ac,by
          funext i j; simp [ofMissing,and_assoc,and_left_comm,and_comm]⟩
      · exact ⟨c,b,a,le_of_not_ge bc,le_of_not_ge ab,by
          funext i j; simp [ofMissing,and_assoc,and_left_comm,and_comm]⟩

theorem canonical_from_replay {lookup : ℕ→ℕ} (replay :
    ∀ a b c : Fin 29,a≤b → b≤c → ∃ w,Verify lookup a b c w)
    {G : Graph 8} (fg : Forward G) (dense : 25≤arcCount G univ) :
    Iso G (graphOfCode (lookup (key G))) := by
  obtain ⟨a,b,c,rfl⟩ := represent fg dense
  obtain ⟨a',b',c',ab,bc,e⟩ := sort_missing a b c
  rw [e]
  obtain ⟨w,ok⟩ := replay a' b' c' ab bc
  exact certificate_sound ok

theorem reconstruct_forward_from_replay {lookup : ℕ→ℕ} (replay :
    ∀ a b c : Fin 29,a≤b → b≤c → ∃ w,Verify lookup a b c w)
    {G H : Graph 8} (fg : Forward G) (fh : Forward H) (dense : 25≤arcCount G univ)
    (deck : SameDeck G H) : Iso G H := by
  have hd : 25≤arcCount H univ := (arc_reconstruct (by decide : 2≤7) deck) ▸ dense
  obtain ⟨a,ha⟩ := canonical_from_replay replay fg dense
  rw [key_eq deck] at ha
  obtain ⟨b,hb⟩ := canonical_from_replay replay fh hd
  refine ⟨a.trans b.symm,fun i j=>?_⟩
  rw [ha]
  simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using
    (hb (b.symm (a i)) (b.symm (a j))).symm

theorem reconstruct_from_replay {lookup : ℕ→ℕ} (replay :
    ∀ a b c : Fin 29,a≤b → b≤c → ∃ w,Verify lookup a b c w)
    {G H : Graph 8} (deck : SameDeck G H) (acyc : WellFounded (fun i j=>G i j=true))
    (dense : 25≤arcCount G univ) : Iso G H := by
  have h := DagRecognize.dag_recognizable (by decide : 3≤7) deck acyc
  obtain ⟨σ,gF⟩ := topological_numbering G acyc
  obtain ⟨ρ,hF⟩ := topological_numbering H h
  have d' := deck_symm_dag (deck_rename_right σ (deck_symm_dag (deck_rename_right ρ deck)))
  have gr : Iso (rename G σ) G := ⟨σ,fun _ _=>rfl⟩
  have gd := arc_reconstruct (by decide : 2≤7) (DagSeven.sameDeck_of_iso gr)
  obtain ⟨u,hu⟩ := reconstruct_forward_from_replay replay gF hF (gd.symm ▸ dense) d'
  refine ⟨σ.symm.trans (u.trans ρ),fun i j=>?_⟩
  simpa only [Equiv.trans_apply,rename,Equiv.apply_symm_apply] using hu (σ.symm i) (σ.symm j)

#print axioms reconstruct_from_replay
end DagEightDense
