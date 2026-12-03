import CappedLadderForcing

namespace CappedLadder
open Finset SimpleGraph
open private hit_twins height_step from CappedLadderForcing
set_option maxHeartbeats 16000000

private theorem twin_left {S : Finset V} (h : Forces S) :
    ∃ v∈S,v=0 ∨ v=1 := by
  rcases hit_twins h 0 1 (by decide) (by decide +kernel) with l|r
  · exact ⟨0,l,Or.inl rfl⟩
  · exact ⟨1,r,Or.inr rfl⟩

private theorem twin_right {S : Finset V} (h : Forces S) :
    ∃ v∈S,v=30 ∨ v=31 := by
  rcases hit_twins h 30 31 (by decide) (by decide +kernel) with l|r
  · exact ⟨30,l,Or.inl rfl⟩
  · exact ⟨31,r,Or.inr rfl⟩

private theorem no_common_near : ∀ u a b : V,(a=0 ∨ a=1) → (b=30 ∨ b=31) →
    ¬(u=a ∨ G.Adj u a) ∨ ¬(u=b ∨ G.Adj u b) := by
  intro u
  fin_cases u <;> decide +kernel

private theorem stable_size_three {S : Finset V} (L R : V)
    (lm : L∈S) (rm : R∈S) (l : L=0 ∨ L=1) (r : R=30 ∨ R=31)
    (small : S.card≤3) : Stable (S : Set V) := by
  intro v vv w vw others
  by_contra! avoid
  let B := insert v ((G.neighborFinset v).erase w)
  have size : B.card=3 := by
    have swe : w∈G.neighborFinset v := (G.mem_neighborFinset v w).mpr vw
    rw [card_insert_of_notMem,card_erase_of_mem swe,card_neighborFinset_eq_degree,cubic]
    simp [G.mem_neighborFinset]
  have sub : B⊆S := by
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact vv
    · exact others x ((G.mem_neighborFinset v x).mp (mem_erase.mp h).2) (mem_erase.mp h).1
  have equal : B=S := eq_of_subset_of_card_le sub (by omega)
  have near (u : V) (h : u∈S) : v=u ∨ G.Adj v u := by
    rw [←equal] at h
    rcases mem_insert.mp h with e|e
    · exact Or.inl e.symm
    · exact Or.inr ((G.mem_neighborFinset v u).mp (mem_erase.mp e).2)
  rcases no_common_near v L R l r with e|e
  · exact e (near L lm)
  · exact e (near R rm)

theorem zero_exact : zero=4 := by
  apply le_antisymm zero_upper
  let A : Set ℕ := {n | ∃ S : Finset V,Forces S ∧ S.card=n}
  have all : Forces univ := fun _ h _ v=>h (mem_univ v)
  obtain ⟨S,hS,sz⟩ := Nat.sInf_mem (show A.Nonempty from ⟨34,univ,all,by decide +kernel⟩)
  change S.card=zero at sz
  by_contra! z
  have sz' : S.card≤3 := by omega
  obtain ⟨a,am,ha⟩ := twin_left hS
  obtain ⟨b,bm,hb⟩ := twin_right hS
  have e : ∀ v,v∈S := hS S subset_rfl (stable_size_three a b am bm ha hb sz')
  have Sfull := eq_univ_of_forall e
  rw [Sfull,card_univ,Fintype.card_fin] at sz'
  omega

theorem power_exact : power=2 := by
  apply le_antisymm power_upper
  let A : Set ℕ := {n | ∃ S : Finset V,Forces (closed S) ∧ S.card=n}
  have all : Forces (closed univ) := fun X hx _ v=>hx (mem_filter.mpr ⟨mem_univ _,Or.inl (mem_univ _)⟩)
  obtain ⟨S,hS,sz⟩ := Nat.sInf_mem (show A.Nonempty from ⟨34,univ,all,by decide +kernel⟩)
  change S.card=power at sz
  by_contra! small
  obtain ⟨a,am,ha⟩ := twin_left hS
  obtain ⟨b,bm,hb⟩ := twin_right hS
  obtain ⟨u,um,adj⟩ : ∃ u∈S,u=a ∨ G.Adj u a := by
    rcases (mem_filter.mp am).2 with ha'|⟨w,wm,e⟩
    · exact ⟨a,ha',Or.inl rfl⟩
    · exact ⟨w,wm,Or.inr e⟩
  have sing : S={u} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr um)
    rw [card_singleton]
    omega
  have near : u=b ∨ G.Adj u b := by
    rcases (mem_filter.mp bm).2 with hb'|⟨w,wm,e⟩
    · rw [sing] at hb'
      exact Or.inl (mem_singleton.mp hb').symm
    · rw [sing] at wm
      rw [mem_singleton.mp wm] at e
      exact Or.inr e
  rcases no_common_near u a b ha hb with e|e
  · exact e adj
  · exact e near

private theorem stable_small_total {S : Finset V} (h : Total S) (small : S.card≤4) :
    Stable (S : Set V) := by
  obtain ⟨a,am,ah⟩ := twin_left h.1
  obtain ⟨b,bm,bh⟩ := twin_right h.1
  obtain ⟨x,xm,ax⟩ := h.2 a am
  obtain ⟨y,ym,by'⟩ := h.2 b bm
  have a0 : height a=0 := by rcases ah with rfl|rfl <;> rfl
  have b16 : height b=16 := by rcases bh with rfl|rfl <;> rfl
  have x1 : height x≤1 := by have l := height_step a x ax; omega
  have y15 : 15≤height y := by have l := height_step y b by'.symm; omega
  intro v vv w vw others
  by_contra! avoid
  let B := insert v ((G.neighborFinset v).erase w)
  have size : B.card=3 := by
    have swe : w∈G.neighborFinset v := (G.mem_neighborFinset v w).mpr vw
    rw [card_insert_of_notMem,card_erase_of_mem swe,card_neighborFinset_eq_degree,cubic]
    simp [G.mem_neighborFinset]
  have sub : B⊆S := by
    intro z hz
    rcases mem_insert.mp hz with rfl|m
    · exact vv
    · exact others z ((G.mem_neighborFinset v z).mp (mem_erase.mp m).2) (mem_erase.mp m).1
  have near (z : V) (mem : z∈B) : height z≤height v+1 ∧ height v≤height z+1 := by
    rcases mem_insert.mp mem with rfl|e
    · omega
    · have adj := (G.mem_neighborFinset v z).mp (mem_erase.mp e).2
      exact ⟨height_step v z adj,height_step z v adj.symm⟩
  have tooMany (c d : V) (cm : c∈S) (dm : d∈S) (cd : c≠d)
      (cB : c∉B) (dB : d∉B) : False := by
    have inc : B∪{c,d}⊆S := union_subset sub (by
      intro z zm
      simp only [mem_insert,mem_singleton] at zm
      rcases zm with rfl|rfl
      · exact cm
      · exact dm)
    have apart : Disjoint B ({c,d}:Finset V) := by
      refine disjoint_left.mpr ?_
      intro z zm e
      simp only [mem_insert,mem_singleton] at e
      rcases e with rfl|rfl
      · exact cB zm
      · exact dB zm
    have l := card_le_card inc
    rw [card_union_of_disjoint apart,size,card_pair cd] at l
    omega
  by_cases hv : height v≤7
  · exact tooMany b y bm ym by'.ne (fun e=>by have q := (near b e).1; omega)
      (fun e=>by have q := (near y e).1; omega)
  · exact tooMany a x am xm ax.ne (fun e=>by have q := (near a e).2; omega)
      (fun e=>by have q := (near x e).2; omega)

theorem total_exact : total=5 := by
  apply le_antisymm total_upper
  let A : Set ℕ := {n | ∃ S : Finset V,Total S ∧ S.card=n}
  have all : Total univ := by
    refine ⟨fun _ h _ v=>h (mem_univ v),?_⟩
    decide +kernel
  obtain ⟨S,hS,sz⟩ := Nat.sInf_mem (show A.Nonempty from ⟨34,univ,all,by decide +kernel⟩)
  change S.card=total at sz
  by_contra! z
  have sz' : S.card≤4 := by omega
  have e : ∀ v,v∈S := hS.1 S subset_rfl (stable_small_total hS sz')
  have Sfull := eq_univ_of_forall e
  rw [Sfull,card_univ,Fintype.card_fin] at sz'
  omega

#print axioms total_exact
#print axioms zero_exact
#print axioms power_exact
end CappedLadder
