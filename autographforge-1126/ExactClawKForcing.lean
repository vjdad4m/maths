import ClawCographForcing

/-! Exact ordinary k-forcing for connected claw-free cographs, for all k. -/
namespace PlanarComplementForcing
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def capacity (k : ℕ) (u : V) : ℕ :=
  min k (G.degree u) + min k (Gᶜ.degree u)
def maxCapacity (k : ℕ) : ℕ := (univ : Finset V).sup (capacity G k)

theorem cap_le_max (k : ℕ) (a : V) : capacity G k a≤maxCapacity G k :=
  le_sup (f:=capacity G k) (mem_univ a)

theorem cap_maximum [Nonempty V] (k : ℕ) : ∃ a,capacity G k a=maxCapacity G k := by
  obtain ⟨a,_,max⟩ := Finset.exists_max_image (univ : Finset V) (capacity G k) univ_nonempty
  exact ⟨a,le_antisymm (cap_le_max G k a) (Finset.sup_le_iff.mpr max)⟩

theorem white_bound (k : ℕ)
    (discon : ∃ a b,¬Gᶜ.Reachable a b) (claw : ClawFree G)
    (cograph : CographBurning.Cograph G)
    {S : Finset V} (force : TriangleForcing.Forces G k S) :
    ((univ : Finset V)\S).card≤maxCapacity G k := by
  classical
  by_contra! h
  let W := (univ : Finset V)\S
  have stable : TriangleForcing.Stable G k S := by
    intro u hu hcount
    let A := W.filter (G.Adj u)
    let B := W.filter (fun v=>¬G.Adj u v)
    have capA : A.card≤k := by
      have E : (G.neighborFinset u)\S=A := by
        ext v
        simp [mem_sdiff,A,W,and_comm]
      rw [E] at hcount
      exact hcount
    have capB : B.card≤k := at_most_k_avoided G k discon claw cograph force hu
    have SA : A⊆G.neighborFinset u := fun v h=>(G.mem_neighborFinset u v).mpr (mem_filter.mp h).2
    have SB : B⊆Gᶜ.neighborFinset u := by
      intro v hv
      have H := mem_filter.mp hv
      exact (Gᶜ.mem_neighborFinset u v).mpr
        ⟨fun h=>(mem_sdiff.mp H.1).2 (h ▸ hu),H.2⟩
    have al : A.card≤min k (G.degree u) :=
      le_min capA (by simpa only [card_neighborFinset_eq_degree] using card_le_card SA)
    have bl : B.card≤min k (Gᶜ.degree u) :=
      le_min capB (by simpa only [card_neighborFinset_eq_degree] using card_le_card SB)
    have C : A.card+B.card=W.card := card_filter_add_card_filter_not (s:=W) (G.Adj u)
    have q : W.card≤capacity G k u := by
      rw [←C]
      exact Nat.add_le_add al bl
    exact False.elim (Nat.not_lt_of_ge (q.trans (cap_le_max G k u)) h)
  have eq := force S subset_rfl stable
  rw [eq] at h
  simp at h

theorem achieves_capacity (k : ℕ)
    (discon : ∃ a b,¬Gᶜ.Reachable a b) (u : V) :
    ∃ S : Finset V,TriangleForcing.Forces G k S ∧ S.card=Fintype.card V-capacity G k u := by
  classical
  let Umax := G.neighborFinset u
  let Wmax := Gᶜ.neighborFinset u
  obtain ⟨U,subU,cU⟩ := exists_subset_card_eq (s:=Umax)
    (show min k (G.degree u)≤Umax.card from by dsimp only [Umax]; rw [card_neighborFinset_eq_degree]; exact min_le_right _ _)
  obtain ⟨W,subW,cW⟩ := exists_subset_card_eq (s:=Wmax)
    (show min k (Gᶜ.degree u)≤Wmax.card from by dsimp only [Wmax]; rw [card_neighborFinset_eq_degree]; exact min_le_right _ _)
  have nearU {v : V} (h : v∈U) : G.Adj u v := (G.mem_neighborFinset u v).mp (subU h)
  have nearW {v : V} (h : v∈W) : Gᶜ.Adj u v := (Gᶜ.mem_neighborFinset u v).mp (subW h)
  have dis : Disjoint U W := Finset.disjoint_left.mpr
    (fun _ hu hw=>(nearW hw).2 (nearU hu))
  let S := (univ : Finset V)\(U∪W)
  have uS : u∈S := mem_sdiff.mpr ⟨mem_univ _,fun h=>by
    rcases mem_union.mp h with h|h
    · exact (nearU h).ne rfl
    · exact (nearW h).ne rfl⟩
  have UC : U.card≤k := cU ▸ min_le_left _ _
  have WC : W.card≤k := cW ▸ min_le_left _ _
  have T : TriangleForcing.Forces G k S := by
    intro X SX stable
    have white {v : V} (vX : v∉X) : v∈U ∨ v∈W := by
      apply mem_union.mp
      by_contra hh
      exact vX (SX (mem_sdiff.mpr ⟨mem_univ _,hh⟩))
    have neiU : (G.neighborFinset u)\X⊆U := by
      intro v hv
      obtain ⟨a,b⟩ := mem_sdiff.mp hv
      rcases white b with p|p
      · exact p
      · exact False.elim ((nearW p).2 ((G.mem_neighborFinset _ _).mp a))
    have uN := stable u (SX uS) ((card_le_card neiU).trans UC)
    have UI : U⊆X := fun v hv=>uN (subU hv)
    obtain ⟨v,out⟩ := outside_at G discon u
    have uv := cross_adj G out
    have vX : v∈X := uN ((G.mem_neighborFinset u v).mpr uv)
    have neiW : (G.neighborFinset v)\X⊆W := by
      intro w hw
      rcases white (mem_sdiff.mp hw).2 with a|b
      · exact False.elim ((mem_sdiff.mp hw).2 (UI a))
      · exact b
    have vN := stable v vX ((card_le_card neiW).trans WC)
    have WI : W⊆X := by
      intro z hz
      have vz : G.Adj v z := cross_adj G (fun h=>out ((nearW hz).reachable.trans h.symm))
      exact vN ((G.mem_neighborFinset v z).mpr vz)
    apply eq_univ_of_forall
    intro z
    by_contra e
    rcases white e with h|h
    · exact e (UI h)
    · exact e (WI h)
  have C := card_sdiff_add_card_eq_card (subset_univ (U∪W))
  change S.card+(U∪W).card=Fintype.card V at C
  rw [card_union_of_disjoint dis,cU,cW] at C
  exact ⟨S,T,by unfold capacity; omega⟩

theorem forcing_formula [Nonempty V] (k : ℕ)
    (discon : ∃ a b,¬Gᶜ.Reachable a b) (claw : ClawFree G)
    (cograph : CographBurning.Cograph G) :
    TriangleForcing.forcingNumber G k=Fintype.card V-maxCapacity G k := by
  obtain ⟨u,uh⟩ := cap_maximum G k
  obtain ⟨S,hs,sz⟩ := achieves_capacity G k discon u
  rw [uh] at sz
  let A : Set ℕ := {n | ∃ D : Finset V,D.card=n ∧ TriangleForcing.Forces G k D}
  have ptr : (Fintype.card V-maxCapacity G k)∈A := ⟨S,sz,hs⟩
  obtain ⟨X,xm,hx⟩ := Nat.sInf_mem (s:=A) ⟨_,ptr⟩
  have lower := white_bound G k discon claw cograph hx
  have cap := card_sdiff_add_card_eq_card (subset_univ X)
  rw [card_univ] at cap
  change X.card=TriangleForcing.forcingNumber G k at xm
  rw [xm] at cap
  exact le_antisymm (Nat.sInf_le ptr) (by omega)

theorem normalized_exact [Nontrivial V] (k : ℕ) (conn : G.Connected) (claw : ClawFree G)
    (cograph : CographBurning.Cograph G) :
    TriangleForcing.forcingNumber G k=Fintype.card V-maxCapacity G k :=
  forcing_formula G k (CographBurning.complement_disconnected conn cograph) claw cograph

#print axioms normalized_exact
end PlanarComplementForcing
