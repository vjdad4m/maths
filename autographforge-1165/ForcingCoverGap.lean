import ChordalEulerianCover
import ForcingAndCover
import Mathlib.Data.Fintype.Sum

/-! Complete graphs of even order are the only obstruction to
Z + 2 ≤ 2 times the minimum edge cover. -/
namespace ForcingCoverGap
open Finset SimpleGraph MatchingTotal SharpCoverTranslation ChordalMatchSwap
open CographPSD
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def Complete : Prop := ∀ a b,a≠b→G.Adj a b

private theorem forcing_le {S : Finset V} (h : Forces G 1 S) : forcingNumber G 1≤S.card :=
  Nat.sInf_le (s:={n | ∃ S : Finset V,S.card=n ∧ Forces G 1 S}) ⟨S,rfl,h⟩

private theorem force_step {X : Finset V} (st : Stable G 1 X)
    {a b : V} (ha : a∈X) (ab : G.Adj a b)
    (only : ∀ c,G.Adj a c→c∉X→c=b) : b∈X := by
  have sub : (G.neighborFinset a)\X⊆{b} := by
    intro c h
    obtain ⟨nb,out⟩ := mem_sdiff.mp h
    exact mem_singleton.mpr (only c ((G.mem_neighborFinset _ _).mp nb) out)
  have size := card_le_card sub
  rw [card_singleton] at size
  exact st a ha size ((G.mem_neighborFinset _ _).mpr ab)

theorem one_white {a b : V} (ab : G.Adj a b) :
    forcingNumber G 1+1≤Fintype.card V := by
  classical
  let S := (univ : Finset V).erase b
  have h : Forces G 1 S := by
    intro X sub st
    have H (v : V) (out : v∉X) : v=b := by
      by_contra no
      exact out (sub (mem_erase.mpr ⟨no,mem_univ _⟩))
    have bx : b∈X := force_step G st (sub (mem_erase.mpr ⟨ab.ne,mem_univ _⟩)) ab
      (fun v _ out=>H v out)
    exact eq_univ_of_forall (fun v=>by
      by_contra h
      exact h (H v h ▸ bx))
  have sz := card_erase_add_one (mem_univ b)
  rw [card_univ] at sz
  exact (Nat.add_le_add_right (forcing_le G h) 1).trans_eq sz

theorem two_white_of_noncomplete (ni : ∀u,∃ v,G.Adj u v) (notComplete : ¬Complete G) :
    forcingNumber G 1+2≤Fintype.card V := by
  classical
  unfold Complete at notComplete
  push Not at notComplete
  obtain ⟨a,c,ac,non⟩ := notComplete
  obtain ⟨b,ab⟩ := ni a
  have bc : b≠c := fun eq=>non (eq ▸ ab)
  let S := (univ : Finset V)\{b,c}
  have rule : Forces G 1 S := by
    intro X sub st
    have white (u : V) (out : u∉X) : u=b ∨ u=c := by
      by_contra! h
      exact out (sub (by simp [S,h.1,h.2]))
    have ax : a∈X := sub (by simp [S,ab.ne,ac])
    have bx : b∈X := force_step G st ax ab (fun u e out=>(white u out).resolve_right (fun k=>non (k ▸ e)))
    have last (u : V) (out : u∉X) : u=c :=
      (white u out).resolve_left (fun h=>out (h ▸ bx))
    obtain ⟨d,cd⟩ := ni c
    have dx : d∈X := by
      by_contra dd
      exact cd.ne (last d dd).symm
    have cx : c∈X := force_step G st dx cd.symm (fun u _ out=>last u out)
    exact eq_univ_of_forall (fun u=>by
      by_contra no
      exact no (last u no ▸ cx))
  have sz : S.card+2=Fintype.card V := by
    have h := card_sdiff_add_card_eq_card (subset_univ ({b,c}:Finset V))
    simpa [S,card_pair bc] using h
  exact (Nat.add_le_add_right (forcing_le G rule) 2).trans_eq sz

theorem complete_forcing_exact [Nontrivial V] (all : Complete G) :
    forcingNumber G 1+1=Fintype.card V := by
  classical
  obtain ⟨a,b,ab⟩ := exists_pair_ne V
  have upper := one_white G (all a b ab)
  let A : Set ℕ := {n | ∃ S : Finset V,S.card=n ∧ Forces G 1 S}
  have hw : Fintype.card V∈A := ⟨univ,card_univ,
    fun X sub _=>eq_univ_of_forall (fun u=>sub (mem_univ u))⟩
  obtain ⟨S,size,rule⟩ := Nat.sInf_mem (s:=A) ⟨_,hw⟩
  change S.card=forcingNumber G 1 at size
  apply le_antisymm upper
  by_contra! h
  let W := (univ : Finset V)\S
  have C : W.card+S.card=Fintype.card V := by simpa [W] using
    (card_sdiff_add_card_eq_card (subset_univ S))
  have stable : Stable G 1 S := by
    intro u uS hsmall
    have incl : W⊆(G.neighborFinset u)\S := by
      intro v hv
      have z := (mem_sdiff.mp hv).2
      exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr (all u v (fun e=>z (e ▸ uS))),z⟩
    have q := card_le_card incl
    omega
  have eq := rule S subset_rfl stable
  rw [eq,card_univ] at size
  omega

theorem no_isolates_from_cover {E : Family V} (he : EdgeCover G E) :
    ∀ a,∃ b,G.Adj a b := by
  intro a
  obtain ⟨p,hp,ha⟩ := he.2 a
  obtain ⟨d,h,_⟩ := edge_can_be_named_at G (he.1 hp) ha
  exact ⟨d,h⟩

theorem complete_even_cover (h : Complete G) (even : Even (Fintype.card V)) :
    ∃ E : Family V,EdgeCover G E ∧ 2*E.card=Fintype.card V := by
  obtain ⟨m,hm⟩ := even
  let eq : Fintype.card (Fin m⊕Fin m)=Fintype.card V := by
    simp [Fintype.card_sum,hm]
  let e : (Fin m⊕Fin m)≃V := Fintype.equivOfCardEq eq
  let T (i : Fin m) : Finset V := {e (.inl i),e (.inr i)}
  let E := (univ : Finset (Fin m)).image T
  have cover : EdgeCover G E := by
    constructor
    · intro p hp
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      exact pair_mem G (h _ _ (fun g=>Sum.inl_ne_inr (e.injective g)))
    · intro x
      rcases t : e.symm x with i|i
      · have X : e (.inl i)=x := by rw [←t]; simp
        exact ⟨T i,mem_image_of_mem _ (mem_univ i),X ▸ mem_insert_self _ _⟩
      · have X : e (.inr i)=x := by rw [←t]; simp
        exact ⟨T i,mem_image_of_mem _ (mem_univ i),X ▸ mem_insert_of_mem (mem_singleton_self _)⟩
  have lo := cover_at_least_half G cover
  have hi : E.card≤m := by simpa [E] using (card_image_le (s:=(univ : Finset (Fin m))) (f:=T))
  exact ⟨E,cover,by omega⟩

theorem exact_obstruction [Nontrivial V] :
    (∀ E : Family V,EdgeCover G E→forcingNumber G 1+2≤2*E.card) ↔
      (¬Complete G ∨ Odd (Fintype.card V)) := by
  classical
  constructor
  · intro h
    by_cases c : Complete G
    · right
      by_contra odd
      obtain ⟨E,he,sz⟩ := complete_even_cover G c (Nat.not_odd_iff_even.mp odd)
      have A := complete_forcing_exact G c
      have B := h E he
      omega
    · exact Or.inl c
  · rintro (non|⟨k,odd⟩) E he
    · exact (two_white_of_noncomplete G (no_isolates_from_cover G he) non).trans
        (cover_at_least_half G he)
    · obtain ⟨a,b,ab⟩ := exists_pair_ne V
      obtain ⟨c,ac⟩ := no_isolates_from_cover G he a
      have A := one_white G ac
      have B := cover_at_least_half G he
      omega

theorem normalized_1136 [Nontrivial V] (euler : ∀ a,Even (G.degree a))
    {E : Family V} (cover : EdgeCover G E) : forcingNumber G 1+2≤2*E.card := by
  classical
  refine (exact_obstruction G).mpr ?_ E cover
  by_cases all : Complete G
  · right
    obtain ⟨a,_⟩ := exists_pair_ne V |>.imp (fun a h=>h)
    have N : G.neighborFinset a=(univ : Finset V).erase a := by
      ext x
      simp only [mem_neighborFinset,mem_erase,mem_univ,and_true]
      exact ⟨fun h=>h.ne.symm,fun h=>all a x (fun e=>h e.symm)⟩
    have s := card_erase_add_one (mem_univ a)
    rw [←N,card_neighborFinset_eq_degree,card_univ] at s
    obtain ⟨k,h⟩ := euler a
    exact ⟨k,by omega⟩
  · exact Or.inl all

theorem normalized_1168 [Nontrivial V] (has : ∃ F : Family V,EdgeCover G F) :
    ∃ E : Family V,EdgeCover G E ∧ E.card+1≤Fintype.card V := by
  obtain ⟨F,hF⟩ := has
  obtain ⟨a,b,_⟩ := exists_pair_ne V
  obtain ⟨c,ac⟩ := no_isolates_from_cover G hF a
  let M : Family V := {{a,c}}
  have m : Matching M := by simp [Matching,M]
  have sub : M⊆edges G := singleton_subset_iff.mpr (pair_mem G ac)
  obtain ⟨E,he,bound⟩ := cover_extend_matching G (no_isolates_from_cover G hF) sub m
  have sz : M.card=1 := card_singleton _
  exact ⟨E,he,by omega⟩

#print axioms exact_obstruction
#print axioms normalized_1136
#print axioms normalized_1168
end ForcingCoverGap
