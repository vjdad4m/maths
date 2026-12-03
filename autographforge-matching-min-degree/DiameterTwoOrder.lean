import EulerianTriameterBounds

namespace MaximumMatchingAugment.CographOrderTriameter
open SimpleGraph Finset
open EulerianDiameter (triameter)

theorem triameter_order_of_diam2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (co : G.Connected) (d2 : G.diam≤2) :
    triameter G≤Fintype.card V+2 := by
  let _ : Nonempty V := co.nonempty
  have d (x y : V) : G.dist x y≤2 := (G.dist_le_diam (connected_iff_ediam_ne_top.mp co)).trans d2
  have upper : triameter G≤Fintype.card V+2 := by
    unfold triameter
    apply Finset.sup_le
    intro a _
    apply Finset.sup_le
    intro b bm
    apply Finset.sup_le
    intro c cm
    have ab : a≠b := (mem_erase.mp bm).1.symm
    have ac : a≠c := (mem_erase.mp (mem_erase.mp cm).2).1.symm
    have bc : b≠c := (mem_erase.mp cm).1.symm
    have p := d a b
    have q := d a c
    have r := d b c
    by_cases large : 4≤Fintype.card V
    · omega
    · have eq : ({a,b,c}:Finset V).card=3 := by
        rw [card_insert_of_notMem (by simp [ab,ac]),card_pair bc]
      have size := card_le_univ ({a,b,c}:Finset V)
      rw [eq] at size
      have all : ({a,b,c}:Finset V)=univ := eq_of_subset_of_card_le (subset_univ _)
        (by rw [eq,card_univ]; omega)
      obtain ⟨x,e⟩ := (co a b).nonempty_neighborSet_left ab
      change G.Adj a x at e
      have m : x∈({a,b,c}:Finset V) := by rw [all]; exact mem_univ x
      simp only [mem_insert,mem_singleton] at m
      rcases m with ex|ex|ex <;> subst x
      · exact (e.ne rfl).elim
      · have dist := dist_eq_one_iff_adj.mpr e
        omega
      · have dist := dist_eq_one_iff_adj.mpr e
        omega
  exact upper
#print axioms triameter_order_of_diam2
end MaximumMatchingAugment.CographOrderTriameter
