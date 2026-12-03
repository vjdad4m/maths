import DagTailIntersections
import Mathlib.Data.Fintype.EquivFin

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails DagTailIntersections
open scoped BigOperators

namespace DagDegreeSignatures
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

def degreeSet {V : Type} [DecidableEq V]
    (G : V→V→Bool) (S : Finset V) (j : ℕ) : Finset V :=
  S.filter (fun v=>j≤indeg (fun a b=>G b a) S v)

def degreeSignature (G : Graph n) (p : Fin n) (j : Fin n) : ℕ :=
  (degreeSet G univ (j.val+1)).card-(degreeSet G (univ.erase p) (j.val+1)).card

def tailCode (d : ℕ) (j : Fin n) : ℕ := if j.val+1≤d then 1 else 0
def headCode (G : Graph n) (p : Fin n) (j : Fin n) : ℕ :=
  (univ.filter (fun v=>G v p=true ∧ outdeg G v=j.val+1)).card

theorem degreeSet_iso {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : V→V→Bool} {H : W→W→Bool} {S : Finset V} {T : Finset W}
    (e : FIso G S H T) (j : ℕ) : (degreeSet G S j).card=(degreeSet H T j).card := by
  let t : FIso (fun a b=>G b a) S (fun a b=>H b a) T :=
    ⟨e.val,fun a b=>e.property b a⟩
  exact card_filter_iso e.val _ _ (fun i=>by rw [indeg_iso t i])

theorem colorEquiv {V W κ : Type} [Fintype V] [Fintype W] [DecidableEq κ]
    (g : V→κ) (h : W→κ)
    (sz : ∀ k,(univ.filter (fun v=>g v=k)).card=(univ.filter (fun v=>h v=k)).card) :
    ∃ e : V≃W,∀ v,h (e v)=g v := by
  classical
  let f (k : κ) : {v // g v=k} ≃ {v // h v=k} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype] using sz k)
  let e1 := Equiv.sigmaFiberEquiv g
  let e2 := Equiv.sigmaFiberEquiv h
  let e := e1.symm.trans ((Equiv.sigmaCongrRight f).trans e2)
  exact ⟨e,fun v=>(f (g v) ⟨v,rfl⟩).prop⟩

theorem full_outdegree_equiv {G H : Graph (n+1)} (hn : 4≤n) (hd : SameDeck G H) :
    ∃ e : Equiv.Perm (Fin (n+1)),∀ v,outdeg H (e v)=outdeg G v :=
  colorEquiv (outdeg G) (outdeg H)
    (fun j=>reconstruct_indeg_profile hn (transpose_deck hd) j)

private theorem full_degreeSet_eq {G H : Graph (n+1)} (hn : 4≤n) (hd : SameDeck G H) (j : ℕ) :
    (degreeSet G univ j).card=(degreeSet H univ j).card := by
  obtain ⟨e,ee⟩ := full_outdegree_equiv hn hd
  let f : (univ : Finset (Fin (n+1))) ≃ (univ : Finset (Fin (n+1))) :=
    ⟨fun v=>⟨e v,mem_univ _⟩,fun w=>⟨e.symm w,mem_univ _⟩,
      fun v=>Subtype.ext (e.symm_apply_apply v),fun w=>Subtype.ext (e.apply_symm_apply w)⟩
  exact card_filter_iso f _ _ (fun v=>by change j≤outdeg G v ↔ j≤outdeg H (e v); rw [ee v])

private theorem erase_outdeg_eq {G : Graph n} (u p : Fin n) :
    indeg (transpose G) (univ.erase p) u =
      outdeg G u - (if p≠u ∧ G u p=true then 1 else 0) := by
  let A := univ.filter (fun v=>v≠u ∧ G u v=true)
  have orig : outdeg G u=A.card := rfl
  have other : indeg (transpose G) (univ.erase p) u=(A.erase p).card := by
    unfold indeg transpose A
    rw [filter_erase]
  rw [orig,other]
  by_cases h : p≠u ∧ G u p=true
  · have am : p∈A := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [card_erase_of_mem am,if_pos h]
  · have notM : p∉A := fun h' => h (mem_filter.mp h').2
    rw [erase_eq_of_notMem notM,if_neg h,Nat.sub_zero]

theorem signature_tail {G : Graph n} (gt : NoTwoStep G)
    {p : Fin n} (hp : p∈tails G) : degreeSignature G p=tailCode (outdeg G p) := by
  funext j
  let D := degreeSet G univ (j.val+1)
  have e : degreeSet G (univ.erase p) (j.val+1)=D.erase p := by
    ext v
    simp only [degreeSet,D,mem_filter,mem_erase,mem_univ,true_and,and_true]
    change (v≠p ∧ j.val+1≤indeg (transpose G) (univ.erase p) v) ↔
      (v≠p ∧ j.val+1≤outdeg G v)
    rw [erased_outdeg gt hp]
  unfold degreeSignature tailCode
  rw [e]
  change D.card-(D.erase p).card=_
  by_cases h : j.val+1≤outdeg G p
  · have pp : p∈D := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [card_erase_of_mem pp,if_pos h]
    have pos := card_pos.mpr ⟨p,pp⟩
    omega
  · have pp : p∉D := fun e=>h (mem_filter.mp e).2
    rw [erase_eq_of_notMem pp,if_neg h,Nat.sub_self]

theorem signature_receiver {G : Graph n} (_gl : Loopless G)
    {p : Fin n} (hp : p∉tails G) : degreeSignature G p=headCode G p := by
  have zp : outdeg G p=0 := by
    have q := mt tail_mem.mpr hp
    omega
  funext j
  let D := degreeSet G univ (j.val+1)
  let U := degreeSet G (univ.erase p) (j.val+1)
  have sub : U⊆D := by
    intro v hv
    have a := (mem_filter.mp hv).2
    change j.val+1≤indeg (transpose G) (univ.erase p) v at a
    rw [erase_outdeg_eq] at a
    exact mem_filter.mpr ⟨mem_univ _,a.trans (Nat.sub_le _ _)⟩
  have e : D\U=univ.filter (fun v=>G v p=true ∧ outdeg G v=j.val+1) := by
    ext v
    simp only [mem_sdiff,D,U,degreeSet,mem_filter,mem_univ,true_and,mem_erase,and_true]
    change ((j.val+1≤outdeg G v) ∧ ¬(v≠p ∧ j.val+1≤indeg (transpose G) (univ.erase p) v)) ↔
      G v p=true ∧ outdeg G v=j.val+1
    by_cases vp : v=p
    · subst v
      simp [zp]
    · rw [erase_outdeg_eq]
      have ne : p≠v := Ne.symm vp
      by_cases ed : G v p=true <;> simp [ed,vp,ne] <;> omega
  change D.card-U.card=(univ.filter _).card
  rw [←card_sdiff_of_subset sub,e]

theorem same_deck_signature_counts {G H : Graph (n+1)} (hn : 4≤n)
    (d : SameDeck G H) (f : Fin (n+1)→ℕ) :
    (univ.filter (fun p=>degreeSignature G p=f)).card =
    (univ.filter (fun p=>degreeSignature H p=f)).card := by
  classical
  obtain ⟨π,hπ⟩ := d
  have eq (p : Fin (n+1)) : degreeSignature G p=degreeSignature H (π p) := by
    funext j
    obtain ⟨σ,hs⟩ := hπ p
    unfold degreeSignature
    rw [full_degreeSet_eq hn ⟨π,hπ⟩,degreeSet_iso (cardIso σ hs)]
  let e : (univ : Finset (Fin (n+1))) ≃ (univ : Finset (Fin (n+1))) :=
    ⟨fun v=>⟨π v,mem_univ _⟩,fun w=>⟨π.symm w,mem_univ _⟩,
      fun v=>Subtype.ext (π.symm_apply_apply v),fun w=>Subtype.ext (π.apply_symm_apply w)⟩
  exact card_filter_iso e _ _ (fun i=>by change (degreeSignature G i=f) ↔ (degreeSignature H (π i)=f); rw [eq])

private theorem tail_code_counts {G H : Graph (n+1)} (hn : 4≤n)
    (d : SameDeck G H) (f : Fin (n+1)→ℕ) :
    ((tails G).filter (fun p=>tailCode (outdeg G p)=f)).card =
    ((tails H).filter (fun p=>tailCode (outdeg H p)=f)).card := by
  classical
  obtain ⟨π,hπ⟩ := full_outdegree_equiv hn d
  let e : tails G ≃ tails H :=
    ⟨fun p=>⟨π p,tail_mem.mpr (by rw [hπ p]; exact tail_mem.mp p.prop)⟩,
      fun p=>⟨π.symm p,tail_mem.mpr (by rw [←hπ (π.symm p),Equiv.apply_symm_apply]; exact tail_mem.mp p.prop)⟩,
      fun v=>Subtype.ext (π.symm_apply_apply v),fun w=>Subtype.ext (π.apply_symm_apply w)⟩
  exact card_filter_iso e _ _ (fun p=>by
    change (tailCode (outdeg G p)=f) ↔ (tailCode (outdeg H (π p))=f)
    rw [hπ])

private theorem decomposition {G : Graph n} (gl : Loopless G) (gt : NoTwoStep G)
    (f : Fin n→ℕ) :
    (univ.filter (fun p=>degreeSignature G p=f)).card =
      ((tails G).filter (fun p=>tailCode (outdeg G p)=f)).card +
      ((univ\tails G).filter (fun p=>headCode G p=f)).card := by
  classical
  let T := (tails G).filter (fun p=>tailCode (outdeg G p)=f)
  let R := (univ\tails G).filter (fun p=>headCode G p=f)
  have sep : Disjoint T R := by
    refine disjoint_left.mpr ?_
    intro p a b
    exact (mem_sdiff.mp (mem_filter.mp b).1).2 (mem_filter.mp a).1
  have e : univ.filter (fun p=>degreeSignature G p=f)=T∪R := by
    ext p
    by_cases h : p∈tails G
    · simp [T,R,h,signature_tail gt h]
    · simp [T,R,h,signature_receiver gl h]
  rw [e,card_union_of_disjoint sep]

/-- The deck recovers the histogram of incoming source-degree multisets. -/
theorem receiver_codes_reconstructible {G H : Graph (n+1)} (hn : 4≤n)
    (d : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    (f : Fin (n+1)→ℕ) :
    ((univ\tails G).filter (fun p=>headCode G p=f)).card =
    ((univ\tails H).filter (fun p=>headCode H p=f)).card := by
  classical
  have hl := loopless_deck (by omega : 0<n) d gl
  have ht := noTwoStep_deck (by omega : 3≤n) d gt
  have eq := same_deck_signature_counts hn d f
  rw [decomposition gl gt,decomposition hl ht,tail_code_counts hn d] at eq
  omega

#print axioms receiver_codes_reconstructible
end DagDegreeSignatures
