import DagColoredDecode

open Finset
open scoped BigOperators
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails DagDegreeSignatures
open DagColoredDegree

namespace DagColoredDigraph
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

/-- Outgoing-only, incoming-only, reciprocal, or no adjacency. -/
def tag (G : Graph n) (v p : Fin n) : Option (Fin 3) :=
  if G v p then if G p v then some 2 else some 0
  else if G p v then some 1 else none

def weak (G : Graph n) (v p : Fin n) : Bool := G v p || G p v

private theorem tag_arc {G H : Graph n} {a p b q : Fin n} (eq : tag G a p=tag H b q) :
    G a p=H b q ∧ G p a=H q b := by
  cases ga : G a p <;> cases gp : G p a <;> cases hb : H b q <;> cases hq : H q b <;>
    simp_all [tag]

theorem tag_deck {G H : Graph (n+1)} (d : SameDeck G H) : SameColoredDeck (tag G) (tag H) := by
  obtain ⟨π,mate⟩ := d
  refine ⟨π,fun p=>?_⟩
  obtain ⟨σ,h⟩ := mate p
  let e := cardIso σ h
  refine ⟨e.val,fun a b=>?_⟩
  unfold tag
  rw [e.property a b,e.property b a]

private theorem weak_deck {G H : Graph (n+1)} (d : SameDeck G H) : SameDeck (weak G) (weak H) := by
  obtain ⟨π,mate⟩ := d
  refine ⟨π,fun p=>?_⟩
  obtain ⟨σ,h⟩ := mate p
  refine ⟨σ,fun a b=>?_⟩
  have hh (i j : Fin n) : G (p.succAbove i) (p.succAbove j)=
      H ((π p).succAbove (σ i)) ((π p).succAbove (σ j)) := h i j
  simp only [DagPathSquare.card,weak,hh]

theorem mass_weak (G : Graph n) (v : Fin n) :
    mass (vec (tag G) univ v)=outdeg (weak G) v := by
  rw [mass_eq]
  unfold outdeg indeg transpose
  congr 1
  ext p
  rw [mem_filter,mem_filter]
  cases ga : G v p <;> cases gp : G p v <;> simp [mem_filter,tag,weak,ga,gp]

def Sparse (G : Graph (n+1)) : Prop := ∀ v,outdeg (weak G) v<n

private theorem sparse_from_deck {G H : Graph (n+1)} (hn : 4≤n)
    (d : SameDeck G H) (s : Sparse G) : Sparse H := by
  obtain ⟨e,he⟩ := full_outdegree_equiv hn (weak_deck d)
  intro v
  have q := he (e.symm v)
  rw [e.apply_symm_apply] at q
  exact q ▸ s (e.symm v)

/-- The joint counts of outgoing-only, incoming-only and mutual neighbors
are reconstructible from the deck if every vertex has a non-neighbor. -/
theorem three_way_histogram {G H : Graph (n+1)} (hn : 4≤n)
    (d : SameDeck G H) (s : Sparse G) (t : Fin 3→ℕ) :
    histogram (tag G) univ t=histogram (tag H) univ t :=
  histogram_recover (tag_deck d) (fun v=>mass_weak G v ▸ s v)
    (fun v=>mass_weak H v ▸ sparse_from_deck hn d s v) t

theorem reconstruct_separated {G H : Graph (n+1)} (hn : 4≤n)
    (d : SameDeck G H) (gl : Loopless G) (s : Sparse G) {p : Fin (n+1)}
    (sep : SeparatesAt (tag G) p) : Iso G H := by
  have hl := loopless_deck (by omega : 0<n) d gl
  obtain ⟨π,mate⟩ := d
  let q := π p
  obtain ⟨σ,h⟩ := mate p
  let e : FIso G (univ.erase p) H (univ.erase q) := cardIso σ h
  have tag_eq (a b : (univ.erase p : Finset _)) : tag G a b=tag H (e.val a) (e.val b) := by
    unfold tag
    rw [e.property a b,e.property b a]
  have recov := deletion_colors (tag_deck ⟨π,mate⟩) (fun v=>mass_weak G v ▸ s v)
    (fun v=>mass_weak H v ▸ sparse_from_deck hn ⟨π,mate⟩ s v) sep e.val tag_eq
  let τ : Equiv.Perm (Fin (n+1)) := (finSuccEquiv' p).trans
    ((Equiv.optionCongr σ).trans (finSuccEquiv' q).symm)
  have h₀ : τ p=q := by simp [τ]
  have hs (j : Fin n) : τ (p.succAbove j)=q.succAbove (σ j) := by simp [τ]
  have restore (i : Fin n) :
      G (p.succAbove i) p=H (q.succAbove (σ i)) q ∧
      G p (p.succAbove i)=H q (q.succAbove (σ i)) := by
    apply tag_arc
    simpa [e,cardIso] using recov (eraseEquiv p i)
  refine ⟨τ,?_⟩
  intro a b
  by_cases a0 : a=p <;> by_cases b0 : b=p
  · subst a; subst b; rw [h₀,gl,hl]
  · subst a
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq b0
    rw [h₀,hs]
    exact (restore j).2
  · subst b
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq a0
    rw [hs,h₀]
    exact (restore i).1
  · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq a0
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq b0
    rw [hs,hs]
    exact h i j

theorem reconstruct_characteristic {A : Type} [AddCommGroup A] {G H : Graph (n+1)}
    (hn : 4≤n) (d : SameDeck G H) (gl : Loopless G) (s : Sparse G)
    (w : Fin 3→A) (k : A) (inj : Function.Injective (delta w))
    (constant : ∀ v,characteristic w (vec (tag G) univ v)=k) : Iso G H :=
  reconstruct_separated hn d gl s (separates_characteristic w k inj constant 0)

#print axioms three_way_histogram
#print axioms reconstruct_characteristic
end DagColoredDigraph
