import ClawFreePeelExists
import MatchingClawEdgeCover

namespace MaximumMatchingAugment.ClawFreePathPeel
open SimpleGraph Finset MatchingTotal

universe u

private theorem matching_half_aux (n : ℕ) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V=n → G.Connected → ClawFreeTree.ClawFree G →
      ∃ M : Family V, M⊆edges G ∧ Matching M ∧ n/2≤M.card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G _ hn conn claw
    classical
    by_cases small : n<2
    · exact ⟨∅,empty_subset _,by simp [Matching],by simp [Nat.div_eq_of_lt small]⟩
    by_cases two : n=2
    · let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨a⟩ := conn.nonempty
      obtain ⟨b,e⟩ := conn.preconnected.exists_adj_of_nontrivial a
      exact ⟨{{a,b}},singleton_subset_iff.mpr ((edge_iff' G _).mpr ⟨a,b,e,rfl⟩),
        by simp [Matching],by simp [two]⟩
    obtain ⟨a,b,ab,hconn⟩ := exists_peel G conn claw (by omega)
    let W := ↥(Rem a b)
    let H : SimpleGraph W := G.induce (Rem a b)
    let S := ((univ : Finset V).erase a).erase b
    have e : W ≃ ↥S := Equiv.subtypeEquivRight (fun v => by
      change Outside a b v ↔ v∈S
      simp only [Outside,S,mem_erase,mem_univ,and_true]
      exact and_comm)
    have hcard : Fintype.card W=n-2 := by
      rw [Fintype.card_congr e,Fintype.card_coe]
      unfold S
      rw [card_erase_of_mem (by simp [ab.ne.symm]),card_erase_of_mem (mem_univ _),card_univ]
      omega
    have hclaw : ClawFreeTree.ClawFree H := by
      intro v x y z vx vy vz xy xz yz
      exact claw v.val x.val y.val z.val vx vy vz
        (fun e => xy (Subtype.ext e)) (fun e => xz (Subtype.ext e)) (fun e => yz (Subtype.ext e))
    obtain ⟨N,Nsub,Nmatch,Nbound⟩ := ih (n-2) (by omega) H hcard hconn hclaw
    let j : W ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
    let k : Finset W ↪ Finset V := ⟨Finset.map j,Finset.map_injective j⟩
    let L : Family V := N.map k
    have Lsub : L⊆edges G := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
      obtain ⟨x,y,h,rfl⟩ := (edge_iff' H _).mp (Nsub hq)
      exact (edge_iff' G _).mpr ⟨x.val,y.val,h,by simp [k,j]⟩
    have Lmatch : Matching L := by
      intro p hp q hq hne
      obtain ⟨p₀,hp₀,rfl⟩ := mem_map.mp hp
      obtain ⟨q₀,hq₀,rfl⟩ := mem_map.mp hq
      exact (Finset.disjoint_map j).mpr (Nmatch p₀ hp₀ q₀ hq₀ (fun e=>hne (congrArg k e)))
    have inside (p : Finset V) (hp : p∈L) {x : V} (hx : x∈p) : Outside a b x := by
      obtain ⟨p,hp,rfl⟩ := mem_map.mp hp
      obtain ⟨w,_,rfl⟩ := mem_map.mp hx
      exact w.property
    have sep (q : Finset V) (hq : q∈L) : Disjoint {a,b} q := by
      rw [Finset.disjoint_left]
      intro x hx xq
      have out := inside q hq xq
      rcases (show x=a ∨ x=b by simpa using hx) with e|e
      · exact out.1 e
      · exact out.2 e
    have fresh : ({a,b}:Finset V)∉L :=
      fun h => (inside _ h (mem_insert_self _ _)).1 rfl
    refine ⟨insert {a,b} L,insert_subset ((edge_iff' G _).mpr ⟨a,b,ab,rfl⟩) Lsub,
      add_matching Lmatch sep,?_⟩
    rw [card_insert_of_notMem fresh]
    change n/2≤(N.map k).card+1
    rw [card_map]
    omega

theorem matching_half_of_connected_claw_free {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : Family V} (m : IsMaximum G M)
    (conn : G.Connected) (claw : ClawFreeTree.ClawFree G) :
    Fintype.card V/2≤M.card := by
  obtain ⟨N,hs,hm,hl⟩ := matching_half_aux _ G rfl conn claw
  exact hl.trans (m.2.2 _ hs hm)

#print axioms matching_half_of_connected_claw_free
end MaximumMatchingAugment.ClawFreePathPeel
