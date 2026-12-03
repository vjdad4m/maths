import CherryForcing

namespace ForcingAndTreeOrder
open SimpleGraph Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable def number :=
  sInf {n | ∃ S : Finset V, S.card=n ∧ CherryForcing.Forces G S}

/-- An induced four-vertex path supplies a sequence of three zero forces. -/
theorem row5333 (h : Fintype.card V≤number G+2) :
    ¬∃ f : Fin 4 ↪ V,∀ i j : Fin 4,G.Adj (f i) (f j) ↔ (pathGraph 4).Adj i j := by
  classical
  rintro ⟨f,iso⟩
  let a := f 0
  let b := f 1
  let c := f 2
  let d := f 3
  have ab : G.Adj a b := (iso 0 1).2 (by rw [pathGraph_adj]; decide)
  have bc : G.Adj b c := (iso 1 2).2 (by rw [pathGraph_adj]; decide)
  have cd : G.Adj c d := (iso 2 3).2 (by rw [pathGraph_adj]; decide)
  have nac : ¬G.Adj a c := fun p=>(by rw [pathGraph_adj]; decide : ¬(pathGraph 4).Adj 0 2) ((iso 0 2).1 p)
  have nad : ¬G.Adj a d := fun p=>(by rw [pathGraph_adj]; decide : ¬(pathGraph 4).Adj 0 3) ((iso 0 3).1 p)
  have nbd : ¬G.Adj b d := fun p=>(by rw [pathGraph_adj]; decide : ¬(pathGraph 4).Adj 1 3) ((iso 1 3).1 p)
  have bcd : ({b,c,d}:Finset V).card=3 :=
    by simp [b,c,d,f.injective.ne (by decide : (1:Fin 4)≠2),
      f.injective.ne (by decide : (1:Fin 4)≠3),f.injective.ne (by decide : (2:Fin 4)≠3)]
  let S : Finset V := univ \ {b,c,d}
  have complement : S.card=Fintype.card V-3 := by simp [S,card_sdiff,bcd]
  have hcard : 3≤Fintype.card V := bcd ▸ card_le_univ ({b,c,d}:Finset V)
  have good : CherryForcing.Forces G S := by
    intro X base stable
    have ax : a∈X := base (by
      simp [S,a,b,c,d,show (0:Fin 4)≠1 by decide,show (0:Fin 4)≠2 by decide,
        show (0:Fin 4)≠3 by decide])
    have bx : b∈X := stable a ax b ab (by
      intro z e nz
      apply base
      have nc : z≠c := fun eq=>nac (eq ▸ e)
      have nd : z≠d := fun eq=>nad (eq ▸ e)
      simp [S,nz,nc,nd])
    have cx : c∈X := stable b bx c bc (by
      intro z e nz
      by_cases ze : z=b
      · exact ze.symm ▸ bx
      apply base
      have nd : z≠d := fun eq=>nbd (eq ▸ e)
      simp [S,ze,nz,nd])
    have dx : d∈X := stable c cx d cd (by
      intro z _ nz
      by_cases ze : z=b
      · exact ze.symm ▸ bx
      by_cases zc : z=c
      · exact zc.symm ▸ cx
      apply base
      simp [S,ze,zc,nz])
    intro v
    by_cases v1 : v=b
    · exact v1.symm ▸ bx
    by_cases v2 : v=c
    · exact v2.symm ▸ cx
    by_cases v3 : v=d
    · exact v3.symm ▸ dx
    exact base (by simp [S,v1,v2,v3])
  have le : number G≤S.card :=
    Nat.sInf_le (s:={n | ∃ T : Finset V,T.card=n ∧ CherryForcing.Forces G T}) ⟨S,rfl,good⟩
  omega

variable [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem row5334 [Fintype G.edgeSet] (h : Fintype.card V≤G.edgeFinset.card) : ¬G.IsTree := by
  intro tr
  have size := tr.card_edgeFinset
  omega

#print axioms row5333
#print axioms row5334
end ForcingAndTreeOrder
