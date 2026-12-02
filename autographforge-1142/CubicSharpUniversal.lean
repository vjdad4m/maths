import TuttePadding
import CubicOddDeficiency
import SharpCoverTranslation
import CubicResidue

/-! A proof of the sharp cubic edge-cover bound, using Mathlib's Tutte theorem. -/
namespace CubicSharpUniversal
open Finset SimpleGraph MatchingTotal TuttePadding
open scoped Sym2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem pair_in_edges {a b : V} (e : G.Adj a b) :
    ({a,b}:Finset V)∈edges G :=
  mem_image.mpr ⟨s(a,b),G.mem_edgeFinset.mpr e,Sym2.toFinset_mk_eq⟩

private theorem matching_from_pad {k : ℕ} {P : (padded G k).Subgraph}
    (perfect : P.IsPerfectMatching) :
    ∃ M : Family V, M⊆edges G ∧ Matching M ∧ Fintype.card V≤2*M.card+k := by
  classical
  have E := Subgraph.isPerfectMatching_iff.mp perfect
  choose p hp hu using E
  have inv (x : V ⊕ Fin k) : p (p x)=x :=
    (hu (p x) x (hp x).symm).symm
  have inj : Function.Injective p := fun x y h=> (inv x).symm.trans ((congrArg p h).trans (inv y))
  let I : Finset V := univ.filter (fun v=>∃ w : V,p (.inl v)=.inl w)
  let mate (v : V) : V := (p (.inl v)).elim id (fun _=>v)
  have spec (v : V) : v∈I ↔ p (.inl v)=.inl (mate v) := by
    refine ⟨?_,fun h=>mem_filter.mpr ⟨mem_univ _,mate v,h⟩⟩
    intro hv
    obtain ⟨w,hw⟩ := (mem_filter.mp hv).2
    simp [mate,hw]
  have mm {v : V} (h : v∈I) : mate v∈I ∧ mate (mate v)=v := by
    have e := inv (.inl v)
    rw [(spec v).mp h] at e
    refine ⟨mem_filter.mpr ⟨mem_univ _,v,e⟩,?_⟩
    simp [mate,e]
  have adj {v : V} (h : v∈I) : G.Adj v (mate v) := by
    have e := (hp (.inl v))
    rw [(spec v).mp h] at e
    exact P.adj_sub e
  let K := ((univ : Finset V) \ I)
  have ext (v : K) : ∃ t : Fin k,p (.inl v.val)=.inr t := by
    have h := (mem_sdiff.mp v.prop).2
    cases e : p (.inl v.val) with
    | inl w => exact False.elim (h (mem_filter.mpr ⟨mem_univ _,w,e⟩))
    | inr t => exact ⟨t,rfl⟩
  choose out hout using ext
  have boundK : K.card≤k := by
    have io : Function.Injective out := by
      intro a b eq
      apply Subtype.ext
      apply Sum.inl.inj (β:=Fin k)
      exact inj ((hout a).trans (eq ▸ (hout b).symm))
    simpa using Fintype.card_le_of_injective out io
  let edge (v : V) : Finset V := {v,mate v}
  let M := I.image edge
  have Msub : M⊆edges G := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact pair_in_edges G (adj hv)
  have same {v : V} (hv : v∈I) : edge (mate v)=edge v := by
    ext x
    simp [edge,(mm hv).2,or_comm]
  have edgeEq {x v : V} (hv : v∈I) (hx : x∈edge v) : edge x=edge v := by
    rcases (show x=v ∨ x=mate v by simpa [edge] using hx) with rfl|rfl
    · rfl
    · exact same hv
  have Mmatch : Matching M := by
    intro a ha b hb ne
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    rw [Finset.disjoint_left]
    intro x hx hy
    exact ne ((edgeEq hv hx).symm.trans (edgeEq hw hy))
  have U : M.biUnion id=I := by
    ext x
    constructor
    · intro h
      obtain ⟨e,he,hx⟩ := mem_biUnion.mp h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp he
      rcases (show x=v ∨ x=mate v by simpa [edge] using hx) with rfl|rfl
      · exact hv
      · exact (mm hv).1
    · intro hx
      exact mem_biUnion.mpr ⟨edge x,mem_image_of_mem _ hx,mem_insert_self _ _⟩
  have c : I.card=2*M.card := by
    rw [←U]
    change (M.biUnion (fun x=>x)).card=_
    rw [card_biUnion Mmatch]
    calc
      _ = ∑ _e∈M,2 := sum_congr rfl fun e he=>by
        obtain ⟨v,hv,rfl⟩ := mem_image.mp he
        exact card_pair (adj hv).ne
      _ = _ := by simp [Nat.mul_comm]
  have total := card_sdiff_add_card_eq_card (subset_univ I)
  change K.card+I.card=(univ : Finset V).card at total
  rw [card_univ,c] at total
  exact ⟨M,Msub,Mmatch,by omega⟩

theorem matching_bound (degree : ∀ x,G.degree x=3) (conn : G.Connected)
    (tri : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z) :
    ∃ M : Family V, M⊆edges G ∧ Matching M ∧ 11*Fintype.card V≤24*M.card+2 := by
  have even : Even (Fintype.card V) := by
    have H := G.sum_degrees_eq_twice_card_edges
    have E : (∑ v : V,G.degree v)=3*Fintype.card V := by simp [degree,Nat.mul_comm]
    rw [E] at H
    exact ⟨Fintype.card V/2, by omega⟩
  obtain ⟨P,hP⟩ := perfect_extension G even (CubicOddDeficiency.deficiency G degree conn tri)
  obtain ⟨M,hM,hm,hcard⟩ := matching_from_pad G hP
  exact ⟨M,hM,hm,by omega⟩

omit [DecidableEq V] in
private theorem incident (degree : ∀ x,G.degree x=3) (x : V) : ∃ y,G.Adj x y := by
  have h : 0<(G.neighborFinset x).card := by rw [card_neighborFinset_eq_degree,degree]; decide
  obtain ⟨y,hy⟩ := card_pos.mp h
  exact ⟨y,(G.mem_neighborFinset x y).mp hy⟩

theorem sharp_bound_by_order
    (degree : ∀ x,G.degree x=3) (conn : G.Connected)
    (tri : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z) :
    ∃ E : Family V, SharpCoverTranslation.EdgeCover G E ∧
      E.card≤(13*Fintype.card V+2)/24 := by
  obtain ⟨M,hM,hm,hbound⟩ := matching_bound G degree conn tri
  obtain ⟨E,hE,hbound'⟩ := SharpCoverTranslation.cover_extend_matching G (incident G degree) hM hm
  exact ⟨E,hE,by omega⟩

theorem sharp_bound (r : ℕ) (order : Fintype.card V=4*r)
    (degree : ∀ x,G.degree x=3) (conn : G.Connected)
    (tri : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z) :
    ∃ E : Family V, SharpCoverTranslation.EdgeCover G E ∧ E.card≤(13*r)/6 := by
  obtain ⟨M,hM,hm,hbound⟩ := matching_bound G degree conn tri
  exact SharpCoverTranslation.sharp_bound_from_matching G r order (incident G degree) hM hm hbound

theorem sharp_bound_from_residue (r : ℕ) (order : Fintype.card V=4*r)
    (degree : ∀ x,G.degree x=3) (conn : G.Connected)
    (tri : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z) (q : ℕ)
    (replay : CubicResidue.Replay ((univ : Finset V).val.map (fun v=>G.degree v)) q) :
    ∃ E : Family V, SharpCoverTranslation.EdgeCover G E ∧ E.card≤(13*q)/6 := by
  have eq := CubicResidue.replay_unique replay (CubicResidue.degrees_of_cubic G degree r order)
  rw [eq]
  exact sharp_bound G r order degree conn tri

theorem sharp_bound_full_residue
    (degree : ∀ x,G.degree x=3) (conn : G.Connected)
    (tri : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z) {r : ℕ}
    (greedy : CubicResidue.Replay ((univ : Finset V).val.map (fun v=>G.degree v)) r) :
    ∃ E : Family V, SharpCoverTranslation.EdgeCover G E ∧
      E.card+(if Fintype.card V%4=0 then 0 else 1)≤(13*r)/6 := by
  obtain ⟨E,hE,H⟩ := sharp_bound_by_order G degree conn tri
  have q := CubicResidue.exact_cubic_order G degree greedy
  have D := G.sum_degrees_eq_twice_card_edges
  have X : (∑ v : V,G.degree v)=3*Fintype.card V := by simp [degree,Nat.mul_comm]
  rw [X] at D
  refine ⟨E,hE,?_⟩
  split <;> omega

/-- The extra cut condition expected for planar triangle-free cubic graphs.
No planarity axiom is used: a seven-vertex one-edge cut is ruled out explicitly. -/
def NoSevenSingleBoundary : Prop :=
  ∀ s : Finset V,s.card=7 → CubicLocalCut.crossing G s≠1

theorem sharp_bound_if_no_seven
    (degree : ∀ x,G.degree x=3) (conn : G.Connected)
    (tri : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (noSeven : NoSevenSingleBoundary G) :
    ∃ E : Family V, SharpCoverTranslation.EdgeCover G E ∧
      E.card≤Fintype.card V/2+(Fintype.card V+2)/30 := by
  have even : Even (Fintype.card V) := by
    have H := G.sum_degrees_eq_twice_card_edges
    have E : (∑ v : V,G.degree v)=3*Fintype.card V := by simp [degree,Nat.mul_comm]
    rw [E] at H
    exact ⟨Fintype.card V/2, by omega⟩
  have one (s : Finset V) (_ : s.Nonempty) (_ : s≠univ) (odd : Odd s.card)
      (cross : CubicLocalCut.crossing G s=1) : CubicOddDeficiency.branchSize true≤s.card := by
    have h := CubicLocalCut.seven_of_single_crossing G degree tri odd cross
    have ne : s.card≠7 := fun e=>noSeven s e cross
    obtain ⟨q,hq⟩ := odd
    change 9≤s.card
    omega
  have obd := CubicOddDeficiency.deficiency_scaled G true degree conn one
  obtain ⟨P,hP⟩ := perfect_extension_scaled G true even obd
  obtain ⟨M,hM,hm,hcard⟩ := matching_from_pad G hP
  obtain ⟨E,hE,H⟩ := SharpCoverTranslation.cover_extend_matching G (incident G degree) hM hm
  obtain ⟨q,hq⟩ := even
  simp at hcard
  exact ⟨E,hE,by omega⟩

/-- The matching deficiency of a connected cubic graph is at most twice
the number of bridges divided by three, rounded down before doubling. -/
theorem matching_bound_by_bridges (degree : ∀ x,G.degree x=3) (conn : G.Connected) :
    ∃ M : Family V, M⊆edges G ∧ Matching M ∧
      Fintype.card V≤2*M.card+2*(CubicOddDeficiency.bridgeCount G/3) := by
  have even : Even (Fintype.card V) := by
    have H := G.sum_degrees_eq_twice_card_edges
    have E : (∑ v : V,G.degree v)=3*Fintype.card V := by simp [degree,Nat.mul_comm]
    rw [E] at H
    exact ⟨Fintype.card V/2, by omega⟩
  let k := 2*(CubicOddDeficiency.bridgeCount G/3)
  have cut (S : Set V) : (D G S).coe.oddComponents.ncard≤S.ncard+k := by
    have B := CubicOddDeficiency.deficiency_by_bridges G degree conn S
    change 3*(D G S).coe.oddComponents.ncard ≤ 3*S.ncard+2*CubicOddDeficiency.bridgeCount G at B
    have order := left_cut_card G S
    obtain ⟨q,hq⟩ := even
    have parity := odd_ncard_oddComponents ((D G S).coe)
    by_cases h : Odd (D G S).coe.oddComponents.ncard
    · obtain ⟨a,ha⟩ := h
      obtain ⟨b,hb⟩ := parity.mp ⟨a,ha⟩
      dsimp [k]
      omega
    · obtain ⟨a,ha⟩ := Nat.not_odd_iff_even.mp h
      obtain ⟨b,hb⟩ := Nat.not_odd_iff_even.mp (fun t=>h (parity.mpr t))
      dsimp [k]
      omega
  obtain ⟨P,hP⟩ := perfect_extension_of G even ⟨k/2,by dsimp [k]; omega⟩ cut
  exact matching_from_pad G hP

theorem cover_bound_by_bridges (degree : ∀ x,G.degree x=3) (conn : G.Connected) :
    ∃ E : Family V, SharpCoverTranslation.EdgeCover G E ∧
      E.card≤Fintype.card V/2+CubicOddDeficiency.bridgeCount G/3 := by
  obtain ⟨M,hM,hm,hbound⟩ := matching_bound_by_bridges G degree conn
  obtain ⟨E,hE,H⟩ := SharpCoverTranslation.cover_extend_matching G (incident G degree) hM hm
  exact ⟨E,hE,by omega⟩

#print axioms CubicSharpUniversal.cover_bound_by_bridges

#print axioms CubicSharpUniversal.sharp_bound_if_no_seven
#print axioms CubicSharpUniversal.sharp_bound_full_residue
#print axioms CubicSharpUniversal.matching_bound
#print axioms CubicSharpUniversal.sharp_bound_by_order
#print axioms CubicSharpUniversal.sharp_bound
#print axioms CubicSharpUniversal.sharp_bound_from_residue
end CubicSharpUniversal
