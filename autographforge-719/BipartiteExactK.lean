import TwoSidesForcing

/-! Exact ordinary k-forcing on every nonempty complete bipartite graph. -/
namespace PlanarComplementForcing.TwoSides
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem force_iff {label : V→Bool} (co : BipartiteComplete G label)
    (sides : ∀ b : Bool,∃ v,label v=b) (k : ℕ) {S : Finset V} :
    TriangleForcing.Forces G k S ↔
      S.Nonempty ∧ ∀ b : Bool,((side label b)\S).card≤k := by
  classical
  refine ⟨fun force=>⟨?_,white_side_bound G co k force⟩,?_⟩
  · by_contra e
    have st : TriangleForcing.Stable G k S := fun u hu=>(e ⟨u,hu⟩).elim
    have a := force S subset_rfl st
    obtain ⟨v,_⟩ := sides false
    exact e ⟨v,a.symm ▸ mem_univ _⟩
  · rintro ⟨⟨u,hu⟩,white⟩ X SX stable
    have one {v : V} (hv : v∈X) :
        ∀ w,label w=!label v → w∈X := by
      have sub : (G.neighborFinset v)\X ⊆ (side label (!label v))\S := by
        intro z hz
        have nz := (mem_sdiff.mp hz).2
        have l := (co v z).mp ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hz).1)
        have eq : label z=!label v := by
          cases h : label v <;> cases j : label z <;> simp_all
        exact mem_sdiff.mpr ⟨(mem_side label _ z).mpr eq,fun e=>nz (SX e)⟩
      intro w hw
      have ad : G.Adj v w := (co v w).mpr (by rw [hw]; cases label v <;> decide)
      exact stable v hv ((card_le_card sub).trans (white _)) ((G.mem_neighborFinset _ _).mpr ad)
    obtain ⟨v,hv⟩ := sides (!label u)
    have vX := one (SX hu) v hv
    apply eq_univ_of_forall
    intro w
    by_cases q : label w=!label u
    · exact one (SX hu) w q
    · apply one vX w
      rw [hv]
      cases uTag : label u <;> cases wTag : label w <;> simp_all

theorem exact_k {label : V→Bool} (co : BipartiteComplete G label)
    (sides : ∀ b : Bool,∃ v,label v=b) (k : ℕ) :
    TriangleForcing.forcingNumber G k=
      max 1 (Fintype.card V-(min k (side label false).card+min k (side label true).card)) := by
  classical
  let f0 := min k (side label false).card
  let f1 := min k (side label true).card
  let value := max 1 (Fintype.card V-(f0+f1))
  have lower (S : Finset V) (hs : TriangleForcing.Forces G k S) : value≤S.card := by
    obtain ⟨Snon,white⟩ := (force_iff G co sides k).mp hs
    have H (b : Bool) : ((side label b)\S).card≤min k (side label b).card :=
      le_min (white b) (card_le_card sdiff_subset)
    have C := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ,←side_partition label S] at C
    have P := H false
    have Q := H true
    change ((side label false)\S).card≤f0 at P
    change ((side label true)\S).card≤f1 at Q
    have one : 1≤S.card := card_pos.mpr Snon
    exact max_le one (by omega)
  obtain ⟨W0,sub0,c0⟩ := exists_subset_card_eq (s:=side label false)
    (show f0≤(side label false).card from min_le_right _ _)
  obtain ⟨W1,sub1,c1⟩ := exists_subset_card_eq (s:=side label true)
    (show f1≤(side label true).card from min_le_right _ _)
  let W := W0∪W1
  let S := (univ : Finset V)\W
  have dj : Disjoint W0 W1 := Finset.disjoint_left.mpr (fun x hx hy=>by
    have e := (mem_side label false x).mp (sub0 hx)
    have g := (mem_side label true x).mp (sub1 hy)
    rw [e] at g
    contradiction)
  have size := card_sdiff_add_card_eq_card (subset_univ W)
  rw [card_univ] at size
  have wc : W.card=f0+f1 := (card_union_of_disjoint dj).trans (congrArg₂ Nat.add c0 c1)
  have SZ : S.card=Fintype.card V-(f0+f1) := by change S.card+W.card=_ at size; omega
  have whites (b : Bool) : ((side label b)\S).card≤k := by
    have one {x : V} (h : x∉S) : x∈W := by
      by_contra e
      exact h (mem_sdiff.mpr ⟨mem_univ _,e⟩)
    cases b
    · have sub : ((side label false)\S)⊆W0 := by
        intro v hv
        obtain ⟨val,n⟩ := mem_sdiff.mp hv
        rcases mem_union.mp (one n) with a|b
        · exact a
        · have e := (mem_side label false v).mp val
          have j := (mem_side label true v).mp (sub1 b)
          rw [e] at j
          contradiction
      exact (card_le_card sub).trans (c0.symm ▸ min_le_left _ _)
    · have sub : ((side label true)\S)⊆W1 := by
        intro v hv
        obtain ⟨val,n⟩ := mem_sdiff.mp hv
        rcases mem_union.mp (one n) with a|b
        · have e := (mem_side label true v).mp val
          have j := (mem_side label false v).mp (sub0 a)
          rw [e] at j
          contradiction
        · exact b
      exact (card_le_card sub).trans (c1.symm ▸ min_le_left _ _)
  have attain : ∃ T : Finset V, T.card=value ∧ TriangleForcing.Forces G k T := by
    by_cases e : S.Nonempty
    · have one : 1≤S.card := card_pos.mpr e
      exact ⟨S,by dsimp [value]; rw [←SZ,max_eq_right one],(force_iff G co sides k).mpr ⟨e,whites⟩⟩
    · have empty : S=∅ := not_nonempty_iff_eq_empty.mp e
      obtain ⟨v,_⟩ := sides false
      have T : TriangleForcing.Forces G k {v} := by
        apply (force_iff G co sides k).mpr
        refine ⟨⟨v,mem_singleton_self _⟩,fun b=>?_⟩
        have A := whites b
        rw [empty,sdiff_empty] at A
        exact (card_le_card sdiff_subset).trans A
      exact ⟨{v},by dsimp [value]; rw [←SZ,empty,card_empty,max_eq_left (by decide),card_singleton],T⟩
  let A : Set ℕ := {n | ∃ D : Finset V,D.card=n ∧ TriangleForcing.Forces G k D}
  have x : value∈A := attain
  obtain ⟨D,Dn,Force⟩ := Nat.sInf_mem (s:=A) ⟨_,x⟩
  change D.card=TriangleForcing.forcingNumber G k at Dn
  exact le_antisymm (Nat.sInf_le x) (Dn ▸ lower D Force)

#print axioms force_iff
#print axioms exact_k
end PlanarComplementForcing.TwoSides
