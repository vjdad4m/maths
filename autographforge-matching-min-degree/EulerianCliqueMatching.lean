import CliqueEvenMatching

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem no_two_attachments {M : Family V} (m : IsMaximum G M) {C : Finset V}
    (clique : G.IsClique (C:Set V)) (size : C.card=2*M.card)
    {a b x y : V} (ha : a∈C) (hb : b∈C) (ab : a≠b) (hx : x∉C) (hy : y∉C)
    (xy : x≠y) (xa : G.Adj x a) (yb : G.Adj y b) : False := by
  classical
  let T := (C.erase a).erase b
  have tsize : T.card=2*(M.card-1) := by
    unfold T
    rw [card_erase_of_mem (by simp [hb,ab.symm]),card_erase_of_mem ha]
    omega
  have tc : T⊆C := (erase_subset _ _).trans (erase_subset _ _)
  obtain ⟨Q,sub,mat,U,count⟩ := match_even_clique G _ T tsize (clique.subset tc)
  let l : Finset V := {x,a}
  let r : Finset V := {y,b}
  have out (p : Finset V) (hp : p∈Q) {v : V} (hv : v∈p) : v∈T :=
    U ▸ mem_used.mpr ⟨p,hp,hv⟩
  have dl (p : Finset V) (hp : p∈Q) : Disjoint l p := by
    rw [Finset.disjoint_left]
    intro v hv h
    rcases (show v=x ∨ v=a by simpa [l] using hv) with e|e
    · exact hx (e ▸ tc (out p hp h))
    · exact ne_of_mem_erase (mem_of_mem_erase (e ▸ out p hp h)) rfl
  have dr (p : Finset V) (hp : p∈Q) : Disjoint r p := by
    rw [Finset.disjoint_left]
    intro v hv h
    rcases (show v=y ∨ v=b by simpa [r] using hv) with e|e
    · exact hy (e ▸ tc (out p hp h))
    · exact ne_of_mem_erase (e ▸ out p hp h) rfl
  have xb : x≠b := fun e=>hx (e.symm ▸ hb)
  have ay : a≠y := fun e=>hy (e ▸ ha)
  have lr : Disjoint l r := by
    rw [Finset.disjoint_left]
    intro z zl zr
    rcases (show z=x ∨ z=a by simpa [l] using zl) with e|e
    · simp [r,e,xy,xb] at zr
    · simp [r,e,ay,ab] at zr
  have el : l∈edges G := (edge_iff' G _).mpr ⟨x,a,xa,rfl⟩
  have er : r∈edges G := (edge_iff' G _).mpr ⟨y,b,yb,rfl⟩
  have rm : r∉Q := fun h=>hy (tc (out r h (by simp [r])))
  have lm : l∉insert r Q := by
    intro h
    rcases mem_insert.mp h with e|h
    · exact Finset.disjoint_left.mp lr (by simp [l] : x∈l) (e ▸ (by simp [l] : x∈l))
    · exact hx (tc (out l h (by simp [l])))
  have bound := m.2.2 (insert l (insert r Q)) (insert_subset el (insert_subset er sub))
    (add_matching (add_matching mat dr) (fun p hp=>(mem_insert.mp hp).elim (fun e=>e ▸ lr) (dl p)))
  rw [card_insert_of_notMem lm,card_insert_of_notMem rm,count] at bound
  have pos : 0<C.card := card_pos.mpr ⟨a,ha⟩
  omega

theorem row5094 [Nonempty V] {M : Family V} (m : IsMaximum G M)
    (eq : 2*M.card=G.cliqueNum) : ¬∀ x,Even (G.degree x) := by
  classical
  intro even
  obtain ⟨C,c⟩ := G.exists_isNClique_cliqueNum
  have size : C.card=2*M.card := c.card_eq.trans eq.symm
  have cl : G.IsClique (C:Set V) := c.isClique
  have pos : 0<C.card := by
    have cp : 1≤G.cliqueNum := by
      obtain ⟨x⟩ := ‹Nonempty V›
      have k : G.IsClique (↑({x}:Finset V):Set V) := by simp
      simpa using k.card_le_cliqueNum (t:={x})
    omega
  have out (a : V) (ha : a∈C) : ∃ x∉C,G.Adj a x := by
    by_contra! h
    have E : G.neighborFinset a=C.erase a := by
      ext x
      simp only [G.mem_neighborFinset,mem_erase]
      exact ⟨fun e=>⟨e.ne.symm,(Classical.not_not.mp (fun o=>h x o e))⟩,
        fun ⟨ne,hx⟩=>cl ha hx ne.symm⟩
    obtain ⟨k,ek⟩ := even a
    rw [←G.card_neighborFinset_eq_degree,E,card_erase_of_mem ha] at ek
    omega
  obtain ⟨a,ha⟩ := card_pos.mp pos
  obtain ⟨x,hx,ax⟩ := out a ha
  have all (b : V) (hb : b∈C) : G.Adj x b := by
    by_cases h : a=b
    · exact h ▸ ax.symm
    obtain ⟨y,hy,by'⟩ := out b hb
    by_cases e : x=y
    · exact e.symm ▸ by'.symm
    · exact (no_two_attachments G m cl size ha hb h hx hy e ax.symm by'.symm).elim
  have bigger : G.IsClique (↑(insert x C):Set V) := by
    rw [Finset.coe_insert]
    apply (isClique_insert_of_notMem hx).mpr
    exact ⟨cl,all⟩
  have cap := bigger.card_le_cliqueNum (t:=insert x C)
  rw [card_insert_of_notMem hx] at cap
  omega

#print axioms row5094
end MaximumMatchingAugment
