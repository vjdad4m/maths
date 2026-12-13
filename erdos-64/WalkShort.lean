import WalkScales

/-!
# An unconditional alternative for arbitrary graphs of minimum degree three
Either there is a simple dyadic cycle, or there are many pairwise edge-disjoint
short simple cycles. None of the latter cycles is required to be induced.
-/
namespace Erdos64.Walks
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem missing_darts (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset (Sym2 V))
    [DecidableRel (G.deleteEdges S).Adj] :
    (univ.filter (fun a : G.Dart => ¬(G.deleteEdges S).Adj a.fst a.snd)).card ≤ 2*S.card := by
  refine card_le_mul_card_image_of_maps_to (f := Dart.edge) ?_ 2 ?_
  · intro a ha
    have hh := (mem_filter.mp ha).2
    exact of_not_not fun hn => hh (deleteEdges_adj.mpr ⟨a.adj,hn⟩)
  · intro e _
    by_cases he : e ∈ G.edgeSet
    · rw [← G.dart_edge_fiber_card e he]
      exact card_le_card fun a ha =>
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
    · have hh (a : G.Dart) : a.edge ≠ e :=
        fun h => he (h ▸ a.edge_mem)
      simp [hh]

theorem short_avoiding (h : 3 ≤ G.minDegree)
    (none : ∀ (e : ℕ) (v : V) (p : G.Walk v v), 2 ≤ e → p.IsCycle → p.length ≠ 2^e)
    (k : ℕ) (size : 4 * Fintype.card G.Dart < 2^(k*(k+1)/2))
    (S : Finset (Sym2 V)) (few : 8*S.card*(2^(k+4)-1) ≤ Fintype.card G.Dart) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length ≤ 6*k+28 ∧
      Disjoint p.edges.toFinset S := by
  classical
  let F := G.deleteEdges S
  have le : F ≤ G := G.deleteEdges_le S
  have no : ¬ Long F (3*k+14) := by
    intro g
    have few' : 4 * (univ.filter (fun a : G.Dart => ¬ F.Adj a.fst a.snd)).card *
        (2^(k+4)-1) ≤ Fintype.card G.Dart := by
      refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (missing_darts G S))) ?_
      rwa [← mul_assoc,show 4*2 = 8 by rfl]
    obtain ⟨e,v,p,he,_,hc,hp⟩ := robust G F h k size few' g
    exact none e v (p.mapLe le) (by omega) ((Walk.mapLe_isCycle le).mpr hc)
      (by rw [Walk.mapLe,Walk.length_map,hp])
  unfold Long at no
  simp only [not_forall,not_lt,Classical.not_imp] at no
  obtain ⟨v,p,hc,hp⟩ := no
  refine ⟨v,p.mapLe le,(Walk.mapLe_isCycle le).mpr hc,?_,?_⟩
  · rw [Walk.mapLe,Walk.length_map]
    omega
  · rw [Walk.mapLe,Walk.edges_map]
    apply disjoint_left.mpr
    intro e he
    have mem : e ∈ p.edges := by simpa using he
    have hem := p.edges_subset_edgeSet mem
    change e ∈ (G.deleteEdges S).edgeSet at hem
    rw [edgeSet_deleteEdges] at hem
    exact hem.2

theorem many_short (h : 3 ≤ G.minDegree)
    (none : ∀ (e : ℕ) (v : V) (p : G.Walk v v), 2 ≤ e → p.IsCycle → p.length ≠ 2^e)
    (k : ℕ) (size : 4 * Fintype.card G.Dart < 2^(k*(k+1)/2))
    (m : ℕ) (few : 8 * (m * (6*k+28)) * (2^(k+4)-1) ≤ Fintype.card G.Dart) :
    ∃ C : Finset (Finset (Sym2 V)), C.card = m+1 ∧ (C : Set (Finset (Sym2 V))).Pairwise Disjoint ∧
      ∀ E ∈ C, ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length ≤ 6*k+28 ∧
        p.edges.toFinset = E := by
  have construct (n : ℕ) (hn : n ≤ m+1) :
      ∃ C : Finset (Finset (Sym2 V)), C.card = n ∧ (C : Set (Finset (Sym2 V))).Pairwise Disjoint ∧
        ∀ E ∈ C, ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length ≤ 6*k+28 ∧
          p.edges.toFinset = E := by
    induction n with
    | zero => exact ⟨∅,by simp⟩
    | succ n ih =>
      obtain ⟨C,hC,hd,hcy⟩ := ih (by omega)
      let S := C.biUnion id
      have count : S.card ≤ m*(6*k+28) := by
        calc
          _ ≤ ∑ E ∈ C, (id E).card := card_biUnion_le
          _ ≤ ∑ _E ∈ C, (6*k+28) := by
            apply sum_le_sum
            intro E hE
            obtain ⟨v,p,_,hl,rfl⟩ := hcy E hE
            exact (List.toFinset_card_le _).trans (by rwa [Walk.length_edges])
          _ ≤ _ := by
            rw [sum_const,smul_eq_mul,hC]
            exact Nat.mul_le_mul_right _ (by omega)
      obtain ⟨v,p,hp,hl,hs⟩ := short_avoiding h none k size S
        ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 count)).trans few)
      have hd' (E : Finset (Sym2 V)) (he : E ∈ C) : Disjoint p.edges.toFinset E :=
        hs.mono_right (fun x hx => mem_biUnion.mpr ⟨E,he,hx⟩)
      have fresh : p.edges.toFinset ∉ C := by
        intro he
        have hem := disjoint_self.mp (hd' _ he)
        have zero : p.edges.toFinset.card = 0 := by rw [hem]; rfl
        rw [List.toFinset_card_of_nodup hp.edges_nodup,Walk.length_edges] at zero
        have := hp.three_le_length
        omega
      refine ⟨insert p.edges.toFinset C,by rw [card_insert_of_not_mem fresh,hC],?_,?_⟩
      · rw [coe_insert,Set.pairwise_insert]
        exact ⟨hd,fun E he _ => ⟨hd' E he,(hd' E he).symm⟩⟩
      · intro E he
        rcases mem_insert.mp he with rfl | he
        · exact ⟨v,p,hp,hl,rfl⟩
        · exact hcy E he
  exact construct _ le_rfl

end Erdos64.Walks

#print axioms Erdos64.Walks.short_avoiding
#print axioms Erdos64.Walks.many_short
