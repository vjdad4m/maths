import OrdinaryForcingPSD
import OuterTreeSize

namespace TreePSDOne
open SimpleGraph MatchingTotal Finset
open AutoGraphForge373 (round step WhiteConnected PSDSet psd)
open MaximumMatchingAugment.NonplanarOrderRowsFurther
open private chooseMin from OuterTreeSize

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
set_option linter.unusedSectionVars false

private theorem tree_step (tr : G.IsAcyclic) {B : Set V} {a b : V}
    (aB : a∈B) (ab : G.Adj a b) : b∈step G B := by
  classical
  by_cases bB : b∈B
  · exact .inl bB
  refine .inr ⟨bB,a,aB,ab,?_⟩
  intro c ac h
  obtain ⟨hb,hc,path⟩ := h
  let J := G.induce Bᶜ
  let f : J →g G := ⟨Subtype.val,fun h=>h⟩
  obtain ⟨p,hp⟩ := path.exists_isPath
  have pm : (p.map f).IsPath := hp.map (show Function.Injective f from fun _ _ h=>Subtype.ext h)
  have no : a∉(p.map f).support := by
    intro inSup
    rw [Walk.support_map,List.mem_map] at inSup
    obtain ⟨z,_,e⟩ := inSup
    have q : z.val=a := e
    exact z.prop (q.symm ▸ aB)
  have t : (Walk.cons ab (p.map f)).IsPath := pm.cons no
  have last : c∈(Walk.cons ab (p.map f)).support := Walk.end_mem_support _
  simpa using tr.eq_snd_of_adj_start t ac last

theorem upper (tr : G.IsTree) : psd G≤1 := by
  classical
  obtain ⟨root⟩ := tr.connected.nonempty
  let S : Finset V := {root}
  have walk {a b : V} (p : G.Walk a b) (h : ∃ n,a∈round G S n) : ∃ n,b∈round G S n := by
    induction p with
    | nil => exact h
    | @cons a u b e p ih =>
      obtain ⟨n,hn⟩ := h
      exact ih ⟨n+1,tree_step G tr.isAcyclic hn e⟩
  have all (v : V) : ∃ n,v∈round G S n := by
    obtain ⟨p⟩ := tr.connected root v
    exact walk p ⟨0,mem_singleton_self _⟩
  obtain ⟨n,hn⟩ := OrdinaryForcingPSD.at_one_round G S (fun _=>True) (fun v _=>all v)
  exact Nat.sInf_le (s:={n | ∃ D : Finset V,n=D.card ∧ PSDSet G D})
    ⟨S,by simp [S],n,fun x=>hn x trivial⟩

theorem positive [Nonempty V] : 1≤psd G := by
  classical
  have ex : {n | ∃ S : Finset V,n=S.card ∧ PSDSet G S}.Nonempty :=
    ⟨_,univ,rfl,0,fun _=>mem_univ _⟩
  obtain ⟨S,sz,n,all⟩ := Nat.sInf_mem ex
  by_contra! h
  have zero : S.card=0 := by change psd G=_ at sz; omega
  have eq := card_eq_zero.mp zero
  have none : ∀ k,round G (∅ : Finset V) k=(∅ : Set V) := by
    intro k
    induction k with
    | zero => simp [round]
    | succ k ih => change step G (round G ∅ k)=∅; rw [ih]; ext v; simp [step]
  obtain ⟨x⟩ := ‹Nonempty V›
  rw [eq,none] at all
  exact all x

theorem exact_one (tr : G.IsTree) : psd G=1 := by
  have : Nonempty V := tr.connected.nonempty
  exact (upper G tr).antisymm (positive G)

private theorem outer_pos (valid : ∃ D,OuterConnected G D) : 1≤outerNumber G := by
  obtain ⟨D,s,ok⟩ := chooseMin G valid
  obtain ⟨a⟩ := ok.2.nonempty
  obtain ⟨w,wd,_⟩ := (ok.1 a.val).resolve_left a.prop
  have p := card_pos.mpr (show D.Nonempty from ⟨w,wd⟩)
  omega

theorem row5356 (valid : ∃ D,OuterConnected G D)
    (h : outerNumber G+1<2*psd G) : ¬G.IsTree := by
  intro t
  have a := exact_one G t
  have b := outer_pos G valid
  omega

theorem row5366 (valid : ∃ D,OuterConnected G D)
    (h : outerNumber G<psd G) : ¬G.IsTree := by
  intro t
  have a := exact_one G t
  have b := outer_pos G valid
  omega

#print axioms exact_one
#print axioms row5356
#print axioms row5366
end TreePSDOne
