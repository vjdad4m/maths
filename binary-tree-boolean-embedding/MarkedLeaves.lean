import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Induction
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi

/-! A root-transversal refinement of the necessary leaf-count condition in
D. Pálvölgyi's https://mathoverflow.net/questions/168099. The depth-14 obstruction
it recovers was already noted in that question. This is not a disproof of the
additive-one conjecture. -/
namespace OMA.S_mo_168099

abbrev Node (d : ℕ) := {w : List Bool // w.length ≤ d}

def Embeds (d n : ℕ) : Prop :=
  ∃ f : Node d → Finset (Fin n), Function.Injective f ∧
    ∀ (u v : Node d) (b : Bool), v.val = u.val ++ [b] → f u ⊂ f v

namespace Witness

def cap (d n : ℕ) : ℕ := ∑ i ∈ (Finset.range (n+1)).filter (d ≤ ·), n.choose i

def largeSubsets {α : Type*} (d : ℕ) (U : Finset α) : Finset (Finset α) :=
  U.powerset.filter (fun S => d ≤ S.card)

theorem card_largeSubsets {α : Type*} (d : ℕ) (U : Finset α) :
    (largeSubsets d U).card = cap d U.card := by
  classical
  have he : largeSubsets d U =
      ((Finset.range (U.card+1)).filter (d ≤ ·)).biUnion (fun i => U.powersetCard i) := by
    ext S
    simp only [largeSubsets, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · intro ⟨hs, hd⟩
      exact ⟨S.card, ⟨Nat.lt_succ_of_le (Finset.card_le_card hs),hd⟩,hs,rfl⟩
    · rintro ⟨i,⟨_,hi⟩,hs,rfl⟩
      exact ⟨hs,hi⟩
  rw [he, Finset.card_biUnion (U.pairwise_disjoint_powersetCard.set_pairwise _)]
  simp only [Finset.card_powersetCard, cap]

/-- Each of the two first-level children supplies a coordinate met by its entire subtree.
Even if the marks coincide there is an (n-2)-set avoiding both. -/
theorem two_marks_bound {d n : ℕ} (h : Embeds (d+1) n) :
    2^(d+1) + cap (d+1) (n-2) ≤ cap (d+1) n := by
  classical
  obtain ⟨f,hf,he⟩ := h
  let child (b : Bool) : Node (d+1) := ⟨[b], by simp⟩
  have hne (b : Bool) : (f (child b)).Nonempty := by
    have hh := Finset.card_lt_card (he ⟨[],by simp⟩ (child b) b rfl)
    exact Finset.card_pos.mp (by omega)
  choose mark hmark using hne
  have hp : ({mark false, mark true} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  let D : Finset (Fin n) := {mark false, mark true}
  have hcard : n-2 ≤ (Finset.univ \ D).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    dsimp [D]
    omega
  obtain ⟨A,hA,hAc⟩ := Finset.exists_subset_card_eq hcard
  have out (b : Bool) : mark b ∉ A := by
    intro hm
    have hh := (Finset.mem_sdiff.mp (hA hm)).2
    cases b <;> simp [D] at hh
  let leaf (a : Bool × (Fin d → Bool)) : Node (d+1) := ⟨a.1 :: List.ofFn a.2,by simp⟩
  have grow (b : Bool) (t : List Bool) (ht : t.length ≤ d) :
      mark b ∈ f ⟨b::t,by simpa using ht⟩ ∧ t.length+1 ≤ (f ⟨b::t,by simpa using ht⟩).card := by
    induction t using List.reverseRecOn with
    | nil => exact ⟨hmark b, Finset.card_pos.mpr ⟨mark b,hmark b⟩⟩
    | append_singleton t a ih =>
      have hsz : t.length+1 ≤ d := by simpa using ht
      obtain ⟨hm,hc⟩ := ih (by omega)
      have hsub := he ⟨b::t,by simp; omega⟩ ⟨b::(t++[a]),by simpa using ht⟩ a rfl
      refine ⟨hsub.le hm, ?_⟩
      have := Finset.card_lt_card hsub
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
      omega
  let U : Finset (Fin n) := Finset.univ
  let Elig := largeSubsets (d+1) U \ largeSubsets (d+1) A
  let g (a : Bool × (Fin d → Bool)) : ↥Elig :=
    ⟨f (leaf a),by
      obtain ⟨hm,hc⟩ := grow a.1 (List.ofFn a.2) (by simp)
      have rank : d+1 ≤ (f (leaf a)).card := by simpa [leaf] using hc
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), rank⟩, ?_⟩
      intro bad
      exact out a.1 (Finset.mem_powerset.mp (Finset.mem_filter.mp bad).1 hm)⟩
  have hg : Function.Injective g := by
    rintro ⟨a,s⟩ ⟨b,t⟩ hs
    have hw := congrArg Subtype.val (hf (congrArg Subtype.val hs))
    obtain ⟨rfl,hst⟩ := List.cons.inj (show a :: List.ofFn s = b :: List.ofFn t from hw)
    exact congrArg _ (List.ofFn_injective hst)
  have hh := Fintype.card_le_of_injective g hg
  have hsub : largeSubsets (d+1) A ⊆ largeSubsets (d+1) U := by
    intro S hS
    obtain ⟨_,hc⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),hc⟩
  have hh' : 2 * 2^d ≤ Elig.card := by
    simpa using hh
  dsimp [Elig] at hh'
  rw [Finset.card_sdiff_of_subset hsub, card_largeSubsets, card_largeSubsets, hAc] at hh'
  have hm := Finset.card_le_card hsub
  rw [card_largeSubsets,card_largeSubsets,hAc] at hm
  dsimp [U] at hh' hm
  simp only [Fintype.card_fin] at hh' hm
  rw [pow_succ]
  omega

theorem not_embeds_fourteen_nineteen : ¬ Embeds 14 19 := by
  intro he
  have hh := two_marks_bound (d:=13) he
  exact (by decide +kernel : ¬ (2^(13+1) + cap (13+1) (19-2) ≤ cap (13+1) 19)) hh

theorem not_embeds_twentyseven_thirtysix : ¬ Embeds 27 36 := by
  intro he
  have hh := two_marks_bound (d:=26) he
  exact (by decide +kernel : ¬ (2^(26+1) + cap (26+1) (36-2) ≤ cap (26+1) 36)) hh

theorem not_embeds_eightyseven_114 : ¬ Embeds 87 114 := by
  intro he
  have hh := two_marks_bound (d:=86) he
  exact (by decide +kernel : ¬ (2^(86+1) + cap (86+1) (114-2) ≤ cap (86+1) 114)) hh

/-- The raw numerical test accepts these dimensions, so the strengthened obstruction really
does give additional information. -/
theorem raw_test_accepts :
    2^14 ≤ cap 14 19 ∧ 2^27 ≤ cap 27 36 ∧ 2^87 ≤ cap 87 114 := by decide +kernel

#print axioms two_marks_bound
#print axioms not_embeds_twentyseven_thirtysix
end Witness
end OMA.S_mo_168099
