import Normalized1816
import LapOrderEquality
import LapOrderBound

open Finset Matrix Polynomial SimpleGraph
namespace CographSpectrum
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev IsCograph := CographResidue1816.Cograph G

theorem connected_cograph_top (n2 : 2≤Fintype.card V) (con : G.Connected) (cog : IsCograph G) :
    IsGreatest {a : ℝ | (G.lapMatrix ℝ).charpoly.IsRoot a} (Fintype.card V:ℝ) := by
  classical
  let : Nonempty V := con.nonempty
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have disc : ¬Gᶜ.Connected := fun hc=>cog (CographStructure1816.four_of_connected_complement G con hc)
  exact ⟨(LapComplement.order_root_iff G).mpr disc,fun _ h=>LapComplement.root_le_order G h⟩

noncomputable def diameter := univ.sup fun x : V=>univ.sup fun y : V=>G.dist x y

theorem cograph_diameter_at_most_two (n2 : 2≤Fintype.card V) (con : G.Connected) (cog : IsCograph G) :
    diameter G≤2 := by
  unfold diameter
  exact Finset.sup_le (fun u _=>Finset.sup_le (fun v _=>CographResidue1816.dist_le_two G n2 con cog u v))

theorem connected_order_two_dist (n : Fintype.card V=2) (con : G.Connected) (u v : V) :
    G.dist u v≤1 := by
  classical
  by_cases same : u=v
  · subst v
    simp
  · have other : ∀ w : V,w=u ∨ w=v := by
      intro w
      by_contra! h
      have three : ({w,u,v} : Finset V).card=3 := by simp [h.1,h.2,same]
      have size := Finset.card_le_univ ({w,u,v} : Finset V)
      omega
    by_contra! hd
    have r := (G.reachable_iff_reflTransGen u v).mp (con u v)
    have walk : ∀ z, Relation.ReflTransGen G.Adj u z → z=u := by
      intro z path
      induction path with
      | refl => rfl
      | tail _ e ih =>
        rcases other _ with h|h
        · exact h
        · rw [ih,h] at e
          exact (not_lt_of_ge ((SimpleGraph.dist_eq_one_iff_adj.mpr e).le) hd).elim
    exact same (walk v r).symm

/-- Physical catalogue row 5014, on its connected nontrivial domain. -/
theorem row5014 (n2 : 2≤Fintype.card V) (con : G.Connected)
    (bound : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a < (3/2)*(diameter G:ℝ)) :
    ¬IsCograph G := by
  intro cog
  have b := bound _ (connected_cograph_top G n2 con cog).1
  by_cases h : Fintype.card V=2
  · have dia : diameter G≤1 := by
      unfold diameter
      exact Finset.sup_le (fun u _=>Finset.sup_le (fun v _=>connected_order_two_dist G h con u v))
    have dia' : (diameter G:ℝ)≤1 := by exact_mod_cast dia
    rw [h] at b
    norm_num at b
    linarith
  · have dia : (diameter G:ℝ)≤2 := by exact_mod_cast cograph_diameter_at_most_two G n2 con cog
    have card : (3:ℝ)≤Fintype.card V := by exact_mod_cast (show 3≤Fintype.card V by omega)
    linarith

#print axioms row5014
end CographSpectrum
