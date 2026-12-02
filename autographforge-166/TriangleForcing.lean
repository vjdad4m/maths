import Mathlib.Order.Lattice.Nat
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A comparison of k-forcing and power domination in triangle-free graphs of
maximum degree at most k+1, k ≥ 2. Cited source row 166 is the k=2 case.
All arguments allow disconnected graphs and isolated vertices. -/
namespace TriangleForcing
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A terminal blue set: no permitted k-force can add a new neighbor. -/
def Stable (k : ℕ) (X : Finset V) : Prop :=
  ∀ u ∈ X, ((G.neighborFinset u) \ X).card ≤ k → G.neighborFinset u ⊆ X

/-- Least-fixed-point definition: the closure of S is all of V iff every
terminal blue superset is all of V. -/
def Forces (k : ℕ) (S : Finset V) : Prop :=
  ∀ X : Finset V, S ⊆ X → Stable G k X → X = univ

def ClosedNbr (S : Finset V) : Finset V :=
  univ.filter (fun v => v∈S ∨ ∃ u∈S, G.Adj u v)

def PowerDominates (S : Finset V) : Prop := Forces G 1 (ClosedNbr G S)

def TriangleFree : Prop := ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → ¬G.Adj y z

private theorem spreads {k : ℕ} (hmax : ∀u, G.degree u ≤ k+1)
    {X : Finset V} (hx : Stable G k X) {u v : V} (huv : G.Reachable u v)
    (hu : u∈X ∧ G.neighborFinset u ⊆ X) : v ∈ X := by
  have step {a b : V} (h : G.Adj a b) (ha : a∈X ∧ G.neighborFinset a ⊆ X) :
      b∈X ∧ G.neighborFinset b ⊆ X := by
    have hb := ha.2 ((G.mem_neighborFinset a b).mpr h)
    refine ⟨hb,hx b hb ?_⟩
    have hsub : (G.neighborFinset b) \ X ⊆ (G.neighborFinset b).erase a := by
      intro z hz
      obtain ⟨hn,hw⟩ := mem_sdiff.mp hz
      exact mem_erase.mpr ⟨fun he => hw (he ▸ ha.1),hn⟩
    have hc := card_le_card hsub
    rw [card_erase_of_mem ((G.mem_neighborFinset b a).mpr h.symm)] at hc
    change _ ≤ G.degree b - 1 at hc
    have := hmax b
    omega
  obtain ⟨p⟩ := huv
  induction p with
  | nil => exact hu.1
  | cons h p ih => exact ih (step h hu)

private theorem component_has_seed {S : Finset V} (hs : PowerDominates G S)
    (c : G.ConnectedComponent) : ∃ v∈S, v∈c.supp := by
  classical
  by_contra! h
  let X := univ.filter fun v => v ∉ c.supp
  have hin : ClosedNbr G S ⊆ X := by
    intro v hv
    have hclosed : v∈S ∨ ∃ u∈S, G.Adj u v := (mem_filter.mp hv).2
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases hclosed with hv|⟨u,hu,hadj⟩
    · exact h v hv
    · exact fun hc => h u hu ((c.mem_supp_congr_adj hadj).mpr hc)
  have hst : Stable G 1 X := by
    intro u hu _ v hv
    have h := (c.mem_supp_congr_adj ((G.mem_neighborFinset u v).mp hv)).mpr
    exact mem_filter.mpr ⟨mem_univ _,fun hv => (mem_filter.mp hu).2 (h hv)⟩
  have he := hs X hin hst
  obtain ⟨v,hv⟩ := c.nonempty_supp
  have hx : v ∈ X := he ▸ mem_univ v
  exact (mem_filter.mp hx).2 hv

/-- In a component of minimum degree at least 3, triangle-freeness makes the
closed neighborhood of one seed terminal for single forcing. -/
private theorem two_seeds {S : Finset V} (hs : PowerDominates G S) (ht : TriangleFree G)
    (c : G.ConnectedComponent) (hmin : ∀ v∈c.supp, 3 ≤ G.degree v) :
    2 ≤ (S.filter fun v => G.connectedComponentMk v=c).card := by
  classical
  obtain ⟨s,hS,hsc⟩ := component_has_seed G hs c
  by_contra! h
  let A := S.filter fun v => G.connectedComponentMk v=c
  have hsa : s∈A := mem_filter.mpr ⟨hS,hsc⟩
  have he (v : V) (hv : v∈S) (hc : v∈c.supp) : v=s :=
    card_le_one.mp (show A.card ≤ 1 by dsimp [A]; omega) v (mem_filter.mpr ⟨hv,hc⟩) s hsa
  let X := univ.filter fun v => v∉c.supp ∨ v=s ∨ G.Adj s v
  have hin : ClosedNbr G S ⊆ X := by
    intro v hv
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    by_cases hc : v∈c.supp
    · right
      rcases (mem_filter.mp hv).2 with hx|⟨u,hu,hadj⟩
      · exact Or.inl (he v hx hc)
      · exact Or.inr (he u hu ((c.mem_supp_congr_adj hadj).mpr hc) ▸ hadj)
    · exact Or.inl hc
  have neighbors {u : V} (hadj : G.Adj s u) :
      G.neighborFinset u \ X = (G.neighborFinset u).erase s := by
    ext z
    simp only [mem_sdiff,mem_erase]
    have hu := (c.mem_supp_congr_adj hadj).mp hsc
    constructor
    · rintro ⟨hz,hn⟩
      exact ⟨fun he => hn (mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inl he)⟩),hz⟩
    · rintro ⟨hne,hz⟩
      have ha := (G.mem_neighborFinset u z).mp hz
      refine ⟨hz,?_⟩
      intro hx
      rcases (mem_filter.mp hx).2 with hc|h|h
      · exact hc ((c.mem_supp_congr_adj ha).mp hu)
      · exact hne h
      · exact ht hadj h ha
  have many {u : V} (hadj : G.Adj s u) : 1 < (G.neighborFinset u \ X).card := by
    rw [neighbors hadj,card_erase_of_mem ((G.mem_neighborFinset u s).mpr hadj.symm)]
    have := hmin u ((c.mem_supp_congr_adj hadj).mp hsc)
    change 1 < G.degree u - 1
    omega
  have hst : Stable G 1 X := by
    intro u hu hn v hv
    have hadj := (G.mem_neighborFinset u v).mp hv
    rcases (mem_filter.mp hu).2 with h|rfl|h
    · exact mem_filter.mpr ⟨mem_univ _,Or.inl (fun hv => h ((c.mem_supp_congr_adj hadj).mpr hv))⟩
    · exact mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inr hadj)⟩
    · exact False.elim ((by omega : ¬1 < (G.neighborFinset u \ X).card) (many h))
  have hsdeg := hmin s hsc
  obtain ⟨u,hu⟩ := (G.degree_pos_iff_exists_adj s).mp (by omega : 0 < G.degree s)
  have hm := many hu
  rw [hs X hin hst] at hm
  have hnil : G.neighborFinset u \ univ = ∅ := by ext x; simp
  rw [hnil,card_empty] at hm
  omega

private theorem component_budget {k : ℕ} (hk : 2 ≤ k) (hmax : ∀u, G.degree u ≤ k+1)
    (ht : TriangleFree G) {S : Finset V} (hs : PowerDominates G S)
    (c : G.ConnectedComponent) :
    ∃ T : Finset V, T.card ≤ (S.filter fun x => G.connectedComponentMk x=c).card ∧
      ∀ X : Finset V, T ⊆ X → Stable G k X → ∀ v∈c.supp, v∈X := by
  classical
  obtain ⟨s,hS,hsc⟩ := component_has_seed G hs c
  have reach {u v : V} (hu : u∈c.supp) (hv : v∈c.supp) : G.Reachable u v :=
    ConnectedComponent.exact ((c.mem_supp_iff u).mp hu |>.trans ((c.mem_supp_iff v).mp hv).symm)
  by_cases h : ∃u∈c.supp, G.degree u ≤ k
  · obtain ⟨u,huc,hu⟩ := h
    refine ⟨{u},?_,?_⟩
    · simpa using (card_pos.mpr ⟨s,mem_filter.mpr ⟨hS,hsc⟩⟩ :
        0 < (S.filter fun x => G.connectedComponentMk x=c).card)
    · intro X hTX hX v hv
      have huX := hTX (mem_singleton_self u)
      have hd : ((G.neighborFinset u) \ X).card ≤ k :=
        (card_le_card sdiff_subset).trans hu
      exact spreads G hmax hX (reach huc hv) ⟨huX,hX u huX hd⟩
  · have hmin (u : V) (hu : u∈c.supp) : 3 ≤ G.degree u := by
      have hn : ¬G.degree u ≤ k := fun he => h ⟨u,hu,he⟩
      omega
    obtain ⟨w,hw⟩ := (G.degree_pos_iff_exists_adj s).mp (by have := hmin s hsc; omega)
    refine ⟨{s,w},?_,?_⟩
    · exact (card_insert_le ..).trans (by simpa using two_seeds G hs ht c hmin)
    · intro X hTX hX v hv
      have hsX : s∈X := hTX (by simp)
      have hwX : w∈X := hTX (by simp)
      have hsub : (G.neighborFinset s) \ X ⊆ (G.neighborFinset s).erase w := by
        intro z hz
        obtain ⟨ha,hb⟩ := mem_sdiff.mp hz
        exact mem_erase.mpr ⟨fun he => hb (he ▸ hwX),ha⟩
      have hc := card_le_card hsub
      rw [card_erase_of_mem ((G.mem_neighborFinset s w).mpr hw)] at hc
      change _ ≤ G.degree s - 1 at hc
      have := hmax s
      exact spreads G hmax hX (reach hsc hv) ⟨hsX,hX s hsX (by omega)⟩

/-- Each power dominating set can be replaced by a no-larger k-forcing set. -/
theorem forcing_witness {k : ℕ} (hk : 2 ≤ k) (hmax : ∀u, G.degree u ≤ k+1)
    (ht : TriangleFree G) {S : Finset V} (hs : PowerDominates G S) :
    ∃ T : Finset V, T.card ≤ S.card ∧ Forces G k T := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  choose T hsize hcover using fun c => component_budget G hk hmax ht hs c
  refine ⟨univ.biUnion T,?_,?_⟩
  · calc
      _ ≤ ∑ c, (T c).card := card_biUnion_le
      _ ≤ ∑ c, (S.filter fun x => G.connectedComponentMk x=c).card :=
        sum_le_sum fun c _ => hsize c
      _ = S.card := by simpa using (sum_card_fiberwise_eq_card_filter S (univ : Finset G.ConnectedComponent) G.connectedComponentMk)
  · intro X hTX hX
    apply eq_univ_of_forall
    intro v
    exact hcover (G.connectedComponentMk v) X
      (fun x hx => hTX (mem_biUnion.mpr ⟨_,mem_univ _,hx⟩)) hX v rfl

noncomputable def forcingNumber (k : ℕ) : ℕ :=
  sInf {n | ∃ S : Finset V, S.card = n ∧ Forces G k S}

noncomputable def powerNumber : ℕ :=
  sInf {n | ∃ S : Finset V, S.card = n ∧ PowerDominates G S}

theorem forcingNumber_le_powerNumber {k : ℕ} (hk : 2 ≤ k) (hmax : ∀u, G.degree u ≤ k+1)
    (ht : TriangleFree G) : forcingNumber G k ≤ powerNumber G := by
  have he : ClosedNbr G univ = univ := eq_univ_of_forall fun v =>
    mem_filter.mpr ⟨mem_univ _,Or.inl (mem_univ v)⟩
  have hall : PowerDominates G univ := by
    intro X hx _
    rw [he] at hx
    exact eq_univ_iff_forall.mpr fun v => hx (mem_univ v)
  obtain ⟨S,hS,hs⟩ := Nat.sInf_mem (s:={n | ∃ S : Finset V, S.card=n ∧ PowerDominates G S})
    ⟨_,univ,rfl,hall⟩
  obtain ⟨T,hts,hT⟩ := forcing_witness G hk hmax ht hs
  exact (Nat.sInf_le (s:={n | ∃ S : Finset V, S.card=n ∧ Forces G k S}) ⟨T,rfl,hT⟩).trans
    (hts.trans (Nat.le_of_eq hS))

/-- AutoGraphForge normalized survivor 166; no nontriviality assumption needed. -/
theorem normalized_166 (h : ∀u, G.degree u ≤ 3) (ht : TriangleFree G) :
    forcingNumber G 2 ≤ powerNumber G := forcingNumber_le_powerNumber G (by decide) h ht

#print axioms forcingNumber_le_powerNumber
#print axioms normalized_166
end TriangleForcing
