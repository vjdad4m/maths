import CographPSD
import MatchingMetricBase

namespace RegularNearDegreeForcing
open SimpleGraph Finset
open MaximumMatchingAugment.MatchingMetricBase (radius eccentricity)
open private spreads from CographPSD
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem edge_seed {k : ℕ} (co : G.Connected) (cap : ∀ a,G.degree a≤k+1)
    {a b : V} (e : G.Adj a b) : CographPSD.Forces G k {a,b} := by
  intro X inc st
  have ab : a∈X := inc (mem_insert_self _ _)
  have bb : b∈X := inc (mem_insert_of_mem (mem_singleton_self _))
  have sub : (G.neighborFinset a \ X) ⊆ (G.neighborFinset a).erase b := by
    intro w hw
    obtain ⟨nb,no⟩ := mem_sdiff.mp hw
    exact mem_erase.mpr ⟨fun h=>no (h.symm ▸ bb),nb⟩
  have c := card_le_card sub
  rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr e),G.card_neighborFinset_eq_degree] at c
  have up := cap a
  exact eq_univ_of_forall (fun v=>spreads G cap st (co.preconnected a v) ⟨ab,st a ab (by omega)⟩)

theorem exact_two {k : ℕ} (co : G.Connected) (reg : G.IsRegularOfDegree (k+1)) :
    CographPSD.forcingNumber G k=2 := by
  obtain ⟨a⟩ := co.nonempty
  obtain ⟨b,e⟩ := (G.degree_pos_iff_exists_adj a).mp (by rw [reg a]; omega)
  have size : ({a,b}:Finset V).card=2 := by simp [e.ne]
  have upper : CographPSD.forcingNumber G k≤2 :=
    Nat.sInf_le (s:={n | ∃ W : Finset V,W.card=n ∧ CographPSD.Forces G k W})
      ⟨{a,b},size,edge_seed G co (fun v=>(reg v).le) e⟩
  apply le_antisymm upper
  apply le_csInf
  · exact ⟨2,{a,b},size,edge_seed G co (fun v=>(reg v).le) e⟩
  · rintro n ⟨S,hS,h⟩
    by_contra! small
    have stable : CographPSD.Stable G k S := by
      intro v vs c
      have m (w : V) (nw : w ∈ G.neighborFinset v) : w ∉ S :=
        fun ws=>((G.mem_neighborFinset v w).mp nw).ne
          (card_le_one.mp (by omega : S.card ≤ 1) v vs w ws)
      have eq : G.neighborFinset v \ S = G.neighborFinset v := by
        ext w
        exact ⟨fun q=>(mem_sdiff.mp q).1,fun q=>mem_sdiff.mpr ⟨q,m w q⟩⟩
      rw [eq,G.card_neighborFinset_eq_degree,reg v] at c
      omega
    have all := h S Subset.rfl stable
    have aa : a∈S := all.symm ▸ mem_univ a
    have bb : b∈S := all.symm ▸ mem_univ b
    exact e.ne (card_le_one.mp (by omega : S.card≤1) a aa b bb)

theorem radius_pos [Nontrivial V] (co : G.Connected) : 1≤radius G := by
  obtain ⟨a,b,ab⟩ := exists_pair_ne V
  apply le_csInf
  · exact ⟨_,a,rfl⟩
  · rintro k ⟨v,rfl⟩
    obtain ⟨w,ne⟩ := exists_ne v
    have dp : 1≤G.dist v w := Nat.one_le_iff_ne_zero.mpr (fun z=>ne.symm (co.dist_eq_zero_iff.mp z))
    exact dp.trans (le_sup (f:=G.dist v) (mem_univ w))

theorem row5531_connected [Nontrivial V] (co : G.Connected)
    (h : 2*radius G<CographPSD.forcingNumber G 2) : ¬∀ a,G.degree a≤3 := by
  intro cap
  have r := radius_pos G co
  obtain ⟨a,b,ab⟩ := exists_pair_ne V
  obtain ⟨w⟩ := co.preconnected a b
  cases w with
  | nil => exact ab rfl
  | @cons a v b e rest =>
    have up : CographPSD.forcingNumber G 2≤2 :=
      Nat.sInf_le (s:={n | ∃ W : Finset V,W.card=n ∧ CographPSD.Forces G 2 W})
        ⟨{a,v},by simp [e.ne],edge_seed G co cap e⟩
    omega

theorem row5530_connected [Nontrivial V] (co : G.Connected)
    (h : 2*radius G<CographPSD.forcingNumber G 2) : ¬G.IsRegularOfDegree 3 :=
  fun c=>row5531_connected G co h (fun v=>(c v).le)

#print axioms exact_two
#print axioms row5530_connected
#print axioms row5531_connected
end RegularNearDegreeForcing
