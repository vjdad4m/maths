import DagDegreeSignatures

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails DagTailIntersections
open DagDegreeSignatures

namespace DagDistinctDegreeReconstruction
set_option maxHeartbeats 8000000

def DistinctTails (G : Graph n) : Prop :=
  ∀ a∈tails G,∀ b∈tails G,outdeg G a=outdeg G b → a=b

def color (G : Graph n) (v : Fin n) : ℕ⊕(Fin n→ℕ) :=
  if v∈tails G then .inl (outdeg G v) else .inr (headCode G v)

def rule {n : ℕ} : (ℕ⊕(Fin n→ℕ)) → (ℕ⊕(Fin n→ℕ)) → Bool
  | .inl d,.inr f => if h : d-1<n then decide (0<f ⟨d-1,h⟩) else false
  | _,_=>false

theorem occurrence_iff {G : Graph n} (gl : Loopless G) (dist : DistinctTails G)
    {a b : Fin n} (am : a∈tails G) {j : Fin n} (e : outdeg G a=j.val+1) :
    0<headCode G b j ↔ G a b=true := by
  constructor
  · intro hp
    obtain ⟨v,hv⟩ := card_pos.mp hp
    have w := (mem_filter.mp hv).2
    have ne := dist a am v (edge_tail gl w.1) (e.trans w.2.symm)
    exact ne.symm ▸ w.1
  · intro ab
    exact card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ab,e⟩⟩

theorem color_rule {G : Graph (n+1)} (gl : Loopless G) (gt : NoTwoStep G)
    (dist : DistinctTails G) : ∀ a b,G a b=rule (color G a) (color G b) := by
  intro a b
  by_cases atail : a∈tails G <;> by_cases btail : b∈tails G
  · simp [color,atail,btail,rule,no_incoming_to_tail gt btail a]
  · have pos := tail_mem.mp atail
    have cap : outdeg G a≤n := indeg_le (transpose G) a
    have r : outdeg G a-1<n+1 := by omega
    simp only [color,atail,btail,if_true,if_false,rule,dif_pos r]
    let j : Fin (n+1) := ⟨outdeg G a-1,r⟩
    have e : outdeg G a=j.val+1 := by dsimp [j]; omega
    have p := occurrence_iff gl dist atail e (b:=b)
    by_cases w : G a b=true
    · simp [w,p.mpr w,j]
    · have q := Bool.eq_false_iff.mpr w
      have fail : ¬0<headCode G b j := mt p.mp w
      simp [q,fail,j]
  · simp [color,atail,btail,rule,no_incoming_to_tail gt btail a]
  · have q : G a b=false := Bool.eq_false_iff.mpr (fun e=>atail (edge_tail gl e))
    simp [color,atail,btail,rule,q]

theorem color_sizes {G H : Graph (n+1)} (hn : 4≤n)
    (hd : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G) :
    ∀ r,(univ.filter (fun v=>color G v=r)).card=(univ.filter (fun v=>color H v=r)).card := by
  classical
  rintro (k|f)
  · have state (X : Graph (n+1)) :
      univ.filter (fun v=>color X v=Sum.inl k) =
        if 0<k then univ.filter (fun v=>outdeg X v=k) else ∅ := by
      ext v
      by_cases h : v∈tails X
      · have z := tail_mem.mp h
        by_cases p : 0<k
        · simp [color,z,p]
        · have e : outdeg X v≠k := by omega
          simp [color,z,p,e]
      · have z : outdeg X v=0 := by have q := mt tail_mem.mpr h; omega
        by_cases p : 0<k
        · have e : k≠0 := by omega
          simp [color,p,z,Ne.symm e]
        · simp [color,z,p]
    rw [state G,state H]
    split
    · exact reconstruct_indeg_profile hn (transpose_deck hd) k
    · rfl
  · have state (X : Graph (n+1)) :
      univ.filter (fun v=>color X v=Sum.inr f) =
        (univ\tails X).filter (fun v=>headCode X v=f) := by
      ext v
      by_cases h : 0<outdeg X v <;> simp [color,h]
    rw [state G,state H]
    exact receiver_codes_reconstructible hn hd gl gt f

theorem reconstruct {G H : Graph (n+1)} (hn : 3≤n)
    (hd : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    (dist : DistinctTails G) : Iso G H := by
  by_cases small : n=3
  · subst n
    exact reconstruct_noTwoStep_four hd gl gt
  have hn' : 4≤n := by omega
  have hl := loopless_deck (by omega : 0<n) hd gl
  have ht := noTwoStep_deck hn hd gt
  obtain ⟨e,he⟩ := full_outdegree_equiv hn' hd
  have distinctH : DistinctTails H := by
    intro a am b bm d
    have ha := he (e.symm a)
    have hb := he (e.symm b)
    rw [Equiv.apply_symm_apply] at ha hb
    have aG : e.symm a∈tails G := tail_mem.mpr (ha ▸ tail_mem.mp am)
    have bG : e.symm b∈tails G := tail_mem.mpr (hb ▸ tail_mem.mp bm)
    exact e.symm.injective (dist _ aG _ bG (ha.symm.trans (d.trans hb)))
  exact iso_of_coloring (color G) (color H) rule
    (color_rule gl gt dist) (color_rule hl ht distinctH) (color_sizes hn' hd gl gt)

theorem reconstruct_dual {G H : Graph (n+1)} (hn : 3≤n)
    (hd : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    (dist : DistinctTails (transpose G)) : Iso G H :=
  transpose_iso (reconstruct hn (transpose_deck hd) gl
    (fun _ _ _ a b=>gt _ _ _ b a) dist)

#print axioms reconstruct
#print axioms reconstruct_dual
end DagDistinctDegreeReconstruction
