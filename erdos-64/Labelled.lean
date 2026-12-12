import Connected
import Mathlib.Data.Fintype.EquivFin

/-!
# The remaining finite hypothesis on labelled adjacency matrices

The first two labels can be prescribed as the two degree-two vertices.
The argument below transports an arbitrary finite graph to this convention,
including its cuts, degrees and ordinary cycles. It does not certify the
code used to search the matrices.
-/

namespace Erdos64
open Finset
open scoped Classical
noncomputable section
variable {V : Type} {n : ℕ}

def matrixEdge (M : Fin n → Fin n → Bool) (i j : Fin n) : Prop := M i j = true

/-- Exact finite input. Only labels 0 and 1 have degree two. -/
def LabelledSearch (N : ℕ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 2 = 0 → n ≤ N →
    ∀ M : Fin n → Fin n → Bool,
      let E := matrixEdge M
      (∀ i, ¬ E i i) → (∀ i j, E i j → E j i) → ConnectedOn univ E →
      (∀ i, degree univ E i = if i.val < 2 then 2 else 3) → ShortCycle univ E

private theorem two_defects {s : Finset V} {E : V → V → Prop}
    (hd : ∀ a ∈ s, 2 ≤ degree s E a ∧ degree s E a ≤ 3)
    (hsum : (∑ a ∈ s, degree s E a) + 2 = #s * 3) :
    #(s.filter (fun a => degree s E a = 2)) = 2 := by
  have e : ∑ a ∈ s, (degree s E a + if degree s E a = 2 then 1 else 0) =
      #s * 3 := by
    apply sum_const_nat
    intro a ha
    have := hd a ha
    split <;> omega
  rw [sum_add_distrib, ← card_filter] at e
  omega

private theorem place_defects (s : Finset V) (hn : 4 ≤ #s)
    (x y : ↥s) (hne : x ≠ y) :
    ∃ e : Fin #s ≃ ↥s, e ⟨0, by omega⟩ = x ∧ e ⟨1, by omega⟩ = y := by
  let i : Fin #s := ⟨0, by omega⟩
  let j : Fin #s := ⟨1, by omega⟩
  let f := s.equivFin.symm
  let g := (Equiv.swap i (f.symm x)).trans f
  have hg : g i = x := by simp [g]
  have h₁ : i ≠ j := by simp [i,j]
  have h₂ : i ≠ g.symm y := by
    intro h
    exact hne (hg.symm.trans ((congrArg g h).trans (g.apply_symm_apply y)))
  refine ⟨(Equiv.swap j (g.symm y)).trans g,?_,?_⟩
  · change g (Equiv.swap j (g.symm y) i) = x
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂,hg]
  · change g (Equiv.swap j (g.symm y) j) = y
    simp

private theorem labelled_degree {s : Finset V} (E : V → V → Prop)
    (e : Fin n ≃ ↥s) (i : Fin n) :
    degree univ (fun i j => E (e i).val (e j).val) i = degree s E (e i).val := by
  refine card_bij (fun j _ => (e j).val)
    (fun j hj => mem_filter.mpr ⟨(e j).property,(mem_filter.mp hj).2⟩)
    (fun _ _ _ _ he => e.injective (Subtype.ext he)) ?_
  intro a ha
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  obtain ⟨j,hj⟩ := e.surjective ⟨a,ha⟩
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,by simpa only [hj] using he⟩,
    congrArg Subtype.val hj⟩

private theorem labelled_cut {I : Type} [Fintype I] {s : Finset V} {E : V → V → Prop}
    (e : I ≃ ↥s) (hc : ConnectedOn s E) :
    ConnectedOn univ (fun i j => E (e i).val (e j).val) := by
  let f (i : I) := (e i).val
  have hf : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  intro u hu hne
  have hstrict : u.image f ⊂ s := by
    constructor
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (e i).property
    · intro h
      apply hu.2
      intro i _
      obtain ⟨j,hj,he⟩ := mem_image.mp (h (show f i ∈ s from (e i).property))
      exact hf he ▸ hj
  obtain ⟨a,ha,b,hb,hab⟩ := hc _ hstrict (hne.image f)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨hb,hbn⟩ := mem_sdiff.mp hb
  obtain ⟨j,hj⟩ := e.surjective ⟨b,hb⟩
  have hval : f j = b := congrArg Subtype.val hj
  have hju : j ∉ u := fun h => hbn (mem_image.mpr ⟨j,h,hval⟩)
  exact ⟨i,hi,j,mem_sdiff.mpr ⟨mem_univ _,hju⟩,by change E (f i) (f j); rw [hval]; exact hab⟩


/-- Relabel any admissible finite graph with its two defects at 0 and 1.
Every labelled cycle maps back to a simple cycle on the original vertices. -/
theorem labelled_connected {N : ℕ} (search : LabelledSearch N) : ConnectedSearch N := by
  intro V s E hn he hu hi hs hc hd hsum
  obtain ⟨x,y,hne,hdft⟩ := card_eq_two.mp (two_defects hd hsum)
  have hx : x ∈ s := (mem_filter.mp (show x ∈ s.filter (fun a => degree s E a = 2)
    by rw [hdft]; simp)).1
  have hy : y ∈ s := (mem_filter.mp (show y ∈ s.filter (fun a => degree s E a = 2)
    by rw [hdft]; simp)).1
  obtain ⟨e,h₀,h₁⟩ := place_defects s hn ⟨x,hx⟩ ⟨y,hy⟩
    (fun h => hne (congrArg Subtype.val h))
  let F (i j : Fin #s) := E (e i).val (e j).val
  have hf (i : Fin #s) : degree univ F i = if i.val < 2 then 2 else 3 := by
    unfold F
    rw [labelled_degree]
    have hxy : degree s E (e i).val = 2 ↔ (e i).val = x ∨ (e i).val = y := by
      have h := mem_filter (s := s) (p := (fun a => degree s E a = 2)) (a := (e i).val)
      rw [hdft,mem_insert,mem_singleton,and_iff_right (e i).property] at h
      exact h.symm
    have h0 : (e i).val = x ↔ i.val = 0 := by
      constructor
      · intro h
        have eq : e i = e ⟨0,by omega⟩ := by rw [h₀]; exact Subtype.ext h
        exact congrArg Fin.val (e.injective eq)
      · intro h
        have eq : i = ⟨0,by omega⟩ := Fin.ext h
        rw [eq,h₀]
    have h1 : (e i).val = y ↔ i.val = 1 := by
      constructor
      · intro h
        have eq : e i = e ⟨1,by omega⟩ := by rw [h₁]; exact Subtype.ext h
        exact congrArg Fin.val (e.injective eq)
      · intro h
        have eq : i = ⟨1,by omega⟩ := Fin.ext h
        rw [eq,h₁]
    rw [h0,h1] at hxy
    have hdi := hd _ (e i).property
    split <;> omega
  let M (i j : Fin #s) := decide (F i j)
  have hm : matrixEdge M = F := by funext i j; simp [matrixEdge,M]
  have h := search #s hn he hu M
  dsimp only at h
  rw [hm] at h
  obtain ⟨m,hₘ,z,hz,hc'⟩ := h (fun i => hi _) (fun i j => hs _ _) (labelled_cut e hc) hf
  exact ⟨m,hₘ,fun i => (e (z i)).val,
    fun _ _ h => hz (e.injective (Subtype.ext h)), fun i => ⟨(e (z i)).property,(hc' i).2⟩⟩

theorem labelled_exclusion {N : ℕ} (search : LabelledSearch N) : Exclusion 2 N :=
  connected_exclusion (labelled_connected search)

variable [Fintype V] [Nonempty V]

theorem labelled_bipartite_bound {t : ℕ} (he : t % 2 = 0)
    (hdiv : ¬ (2*t ∣ 2^(2*t-1))) (search : LabelledSearch (t-2))
    (E : V → V → Prop) (hs : ∀ v w, E v w → E w v)
    (hbi : Bipartite E) (hd : ∀ v, degree univ E v = 3)
    (hfree : ¬ HasPowerCycle univ E) : 4*t ≤ Fintype.card V :=
  bipartite_bound he hdiv (labelled_exclusion search) E hs hbi hd hfree

theorem labelled_bipartite_136 (search : LabelledSearch 32)
    (E : V → V → Prop) (hs : ∀ v w, E v w → E w v)
    (hbi : Bipartite E) (hd : ∀ v, degree univ E v = 3)
    (hfree : ¬ HasPowerCycle univ E) : 136 ≤ Fintype.card V :=
  ordinary_bipartite_136 (labelled_exclusion search) E hs hbi hd hfree

theorem labelled_bipartite_144 (search : LabelledSearch 34)
    (E : V → V → Prop) (hs : ∀ v w, E v w → E w v)
    (hbi : Bipartite E) (hd : ∀ v, degree univ E v = 3)
    (hfree : ¬ HasPowerCycle univ E) : 144 ≤ Fintype.card V :=
  ordinary_bipartite_144 (labelled_exclusion search) E hs hbi hd hfree

#print axioms labelled_connected
#print axioms labelled_exclusion
#print axioms labelled_bipartite_bound
#print axioms labelled_bipartite_136
#print axioms labelled_bipartite_144

end
end Erdos64
