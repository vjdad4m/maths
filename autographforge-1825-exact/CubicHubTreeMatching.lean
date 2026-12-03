import CubicHubTreeDegrees
import MatchingSeparatorPacking

namespace CubicHubTreeModel
open Finset SimpleGraph ClawFreeTree
open private edge_iff from MatchingTotal
open scoped BigOperators
set_option maxHeartbeats 1700000
set_option linter.unusedSimpArgs false

noncomputable section
local instance (t : ℕ) : DecidableEq (V t) := Classical.decEq _

def hubEmbed (t : ℕ) : Hub t↪V t := ⟨Sum.inl,fun _ _ e=>Sum.inl.inj e⟩
def hubs (t : ℕ) : Finset (V t) := univ.map (hubEmbed t)

abbrev Part (t : ℕ) := Fin t ⊕ Leaf t
def piece {t : ℕ} : Part t→Finset (V t)
  | .inl c => univ.map (triEmbed c)
  | .inr c => univ.map (leafEmbed c)

private theorem classification {t : ℕ} (e : Finset (V t))
    (he : e∈MatchingTotal.edges (G t)) : ¬Disjoint e (hubs t) ∨ ∃ c,e⊆piece c := by
  obtain ⟨a,b,ab,rfl⟩ := (edge_iff (G t) e).mp he
  rcases a with h|⟨c,p⟩|⟨c,p⟩
  · exact .inl (Finset.not_disjoint_iff.mpr ⟨_,mem_insert_self _ _,
      mem_map.mpr ⟨h,mem_univ _,rfl⟩⟩)
  · rcases b with h|⟨d,q⟩|⟨d,q⟩
    · exact .inl (Finset.not_disjoint_iff.mpr ⟨_,mem_insert_of_mem (mem_singleton_self _),
        mem_map.mpr ⟨h,mem_univ _,rfl⟩⟩)
    · have e : c=d := ab.1
      subst d
      refine .inr ⟨.inl c,?_⟩
      intro v hv
      rcases (by simpa only [mem_insert,mem_singleton,tri] using hv : v=tri c p ∨ v=tri c q) with e|e
      · exact mem_map.mpr ⟨p,mem_univ _,e.symm⟩
      · exact mem_map.mpr ⟨q,mem_univ _,e.symm⟩
    · exact ab.elim
  · rcases b with h|⟨d,q⟩|⟨d,q⟩
    · exact .inl (Finset.not_disjoint_iff.mpr ⟨_,mem_insert_of_mem (mem_singleton_self _),
        mem_map.mpr ⟨h,mem_univ _,rfl⟩⟩)
    · exact ab.elim
    · have e : c=d := ab.1
      subst d
      refine .inr ⟨.inr c,?_⟩
      intro v hv
      rcases (by simpa only [mem_insert,mem_singleton,leaf] using hv : v=leaf c p ∨ v=leaf c q) with e|e
      · exact mem_map.mpr ⟨p,mem_univ _,e.symm⟩
      · exact mem_map.mpr ⟨q,mem_univ _,e.symm⟩

theorem hubs_card (t : ℕ) : (hubs t).card=2*t+1 := by
  simp [hubs,Hub,Fintype.card_sum]
  omega

theorem leaves_card (t : ℕ) : Fintype.card (Leaf t)=3*t+3 := by
  simp [Leaf,Fintype.card_sum,Fintype.card_prod]
  omega

private theorem part_half (t : ℕ) : (∑ c : Part t,(piece c).card/2)=13*t+12 := by
  rw [Fintype.sum_sum_type]
  have p (c : Fin t) : (piece (.inl c : Part t)).card/2=1 := by simp [piece]
  have q (c : Leaf t) : (piece (.inr c : Part t)).card/2=4 := by simp [piece]
  simp_rw [p,q,sum_const,card_univ,Fintype.card_fin,leaves_card,Nat.nsmul_eq_mul]
  omega

theorem matching_bound (t : ℕ) : matchingNumber (G t)≤15*t+13 := by
  apply csSup_le
  · exact ⟨0,∅,empty_subset _,fun _ p=>by simp at p,rfl⟩
  · rintro _ ⟨M,sub,mat,rfl⟩
    have h := MatchingSeparatorPacking.cap (G t) (hubs t) piece classification M sub mat
    rw [hubs_card,part_half] at h
    omega

#print axioms matching_bound
end
end CubicHubTreeModel
