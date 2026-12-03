import DagTailIntersections

open Finset
open scoped BigOperators
open DagPathSquare DagUniversal DagDegreeDeck

namespace DagMotifDeck
set_option maxHeartbeats 7000000
set_option linter.unusedSectionVars false

abbrev Pattern (m : ℕ) := Fin m → Fin m → Bool

def Matches {m : ℕ} {V : Type} (P : Pattern m) (G : V → V → Bool)
    (f : Fin m → V) : Prop :=
  Function.Injective f ∧ ∀ i j,P i j=true → G (f i) (f j)=true

noncomputable def occurrences {m : ℕ} {V : Type} [Fintype V]
    (P : Pattern m) (G : V → V → Bool) (S : Finset V) : Finset (Fin m→V) := by
  classical
  exact univ.filter fun f=>Matches P G f ∧ ∀ i,f i∈S

private theorem mem_occ {m : ℕ} {V : Type} [Fintype V]
    (P : Pattern m) (G : V → V → Bool) (S : Finset V) (f : Fin m→V) :
    f∈occurrences P G S ↔ Matches P G f ∧ ∀ i,f i∈S := by
  classical
  simp [occurrences]

noncomputable def count {m : ℕ} {V : Type} [Fintype V]
    (P : Pattern m) (G : V → V → Bool) (S : Finset V) : ℕ :=
  (occurrences P G S).card

theorem count_iso {m : ℕ} {V W : Type} [Fintype V] [Fintype W]
    (P : Pattern m) {G : V → V → Bool} {H : W → W → Bool}
    {S : Finset V} {T : Finset W} (e : FIso G S H T) :
    count P G S=count P H T := by
  classical
  let F := occurrences P G S
  let B := occurrences P H T
  let forward (f : F) : B := by
    have h := (mem_occ P G S f.val).mp f.prop
    have fInj := h.1.1
    have fEdges := h.1.2
    have fDomain := h.2
    let lift (i : Fin m) : S := ⟨f.val i,fDomain i⟩
    let g (i : Fin m) : W := (e.val (lift i)).val
    refine ⟨g,(mem_occ P H T g).mpr ⟨⟨?_,?_⟩,fun i=>(e.val (lift i)).prop⟩⟩
    · intro i j eq
      exact fInj (congrArg Subtype.val (e.val.injective (Subtype.ext eq)))
    · intro i j h
      exact (e.property (lift i) (lift j)) ▸ fEdges i j h
  let back (g : B) : F := by
    have h := (mem_occ P H T g.val).mp g.prop
    have gInj := h.1.1
    have gEdges := h.1.2
    have gDomain := h.2
    let lift (i : Fin m) : T := ⟨g.val i,gDomain i⟩
    let f (i : Fin m) : V := (e.val.symm (lift i)).val
    refine ⟨f,(mem_occ P G S f).mpr ⟨⟨?_,?_⟩,fun i=>(e.val.symm (lift i)).prop⟩⟩
    · intro i j eq
      exact gInj (congrArg Subtype.val (e.val.symm.injective (Subtype.ext eq)))
    · intro i j h
      have he := e.property (e.val.symm (lift i)) (e.val.symm (lift j))
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at he
      exact he.trans (gEdges i j h)
  have left : Function.LeftInverse back forward := by
    intro f
    apply Subtype.ext
    funext i
    change (e.val.symm (e.val ⟨f.val i,_⟩)).val=f.val i
    rw [Equiv.symm_apply_apply]
  have right : Function.RightInverse back forward := by
    intro g
    apply Subtype.ext
    funext i
    change (e.val (e.val.symm ⟨g.val i,_⟩)).val=g.val i
    rw [Equiv.apply_symm_apply]
  have h := Fintype.card_congr (Equiv.mk forward back left right)
  rw [Fintype.card_coe,Fintype.card_coe] at h
  exact h

private theorem count_as_sum {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : Pattern m) (G : V → V → Bool) (v : V) :
    count P G (univ.erase v)=
      ∑ f∈occurrences P G univ, if v∈univ.image f then (0:ℕ) else 1 := by
  classical
  let K := occurrences P G univ
  have e : occurrences P G (univ.erase v) = K.filter (fun f=>v∉univ.image f) := by
    ext f
    simp only [mem_filter,K,mem_occ,mem_univ, and_true,mem_erase, and_true]
    simp only [mem_image,mem_univ,true_and,not_exists]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨⟨a,fun _=>trivial⟩,fun i h=>b i h⟩
    · rintro ⟨a,b⟩
      exact ⟨a.1,fun i h=>b i h⟩
  unfold count
  rw [e,card_eq_sum_ones]
  rw [sum_filter]
  apply sum_congr rfl
  intro f _
  by_cases h : v∈univ.image f <;> simp [h]

theorem sum_deleted {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : Pattern m) (G : V → V → Bool) :
    (∑ v : V,count P G (univ.erase v))=(Fintype.card V-m)*count P G univ := by
  classical
  simp_rw [count_as_sum]
  rw [sum_comm]
  have row (f : Fin m→V) (hf : f∈occurrences P G univ) :
      (∑ v : V, if v∈univ.image f then (0:ℕ) else 1)=Fintype.card V-m := by
    have inj := ((mem_occ P G univ f).mp hf).1.1
    have sz : (univ.image f).card=m := by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    calc
      _ = (univ \ univ.image f).card := by
        rw [card_eq_sum_ones]
        have s : (univ : Finset V)\univ.image f=univ.filter (fun v=>v∉univ.image f) := by ext v; simp
        rw [s,sum_filter]
        apply sum_congr rfl
        intro v _
        by_cases h : v∈univ.image f <;> simp [h]
      _ = _ := by rw [card_sdiff_of_subset (subset_univ _),card_univ,sz]
  calc
    _ = ∑ f∈occurrences P G univ,(Fintype.card V-m) := sum_congr rfl row
    _ = _ := by simp [count,Nat.mul_comm]

/-- Directed Kelly counting for any labeled, injective (not necessarily induced) motif. -/
theorem motif_deck {m n : ℕ} (P : Pattern m) (small : m≤n)
    {G H : Graph (n+1)} (hd : SameDeck G H) :
    count P G univ=count P H univ := by
  obtain ⟨π,hπ⟩ := hd
  have h : (∑ v : Fin (n+1),count P G (univ.erase v)) =
      ∑ v : Fin (n+1),count P H (univ.erase v) := by
    calc
      _ = ∑ v : Fin (n+1),count P H (univ.erase (π v)) := by
        apply sum_congr rfl
        intro v _
        obtain ⟨σ,hs⟩ := hπ v
        exact count_iso P (cardIso σ hs)
      _ = _ := Equiv.sum_comp π (fun v=>count P H (univ.erase v))
  rw [sum_deleted,sum_deleted,Fintype.card_fin] at h
  have p : 0<n+1-m := by omega
  exact Nat.eq_of_mul_eq_mul_left p h

#print axioms motif_deck
end DagMotifDeck
