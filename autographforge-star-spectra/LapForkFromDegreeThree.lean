import LapForkBound

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 2600000
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A degree-three vertex in a connected graph of order at least five
has a fork subgraph, because some edge must leave its closed neighborhood. -/
theorem has_fork_of_connected_degree_three (con : G.Connected) (size : 5≤Fintype.card V)
    (c : V) (dc : G.degree c=3) :
    ∃ e : Fin 5 ↪ V,∀ i j,forkGraph.Adj i j → G.Adj (e i) (e j) := by
  classical
  let N := G.neighborFinset c
  let S := insert c N
  have cn : c∉N := by simp [N]
  have C : S.card=4 := by rw [show S=insert c N from rfl,card_insert_of_notMem cn]; simpa [N,dc]
  have outside : ∃ v,v∉S := by
    by_contra! h
    have q : S=(univ : Finset V) := eq_univ_of_forall h
    rw [q,card_univ] at C
    omega
  obtain ⟨out,hout⟩ := outside
  have cross : ∃ d∈N,∃ e∉S,G.Adj d e := by
    by_contra no
    have close (i j : V) (hi : i∈S) (ij : G.Adj i j) : j∈S := by
      by_contra hj
      change i∈insert c N at hi
      rcases mem_insert.mp hi with eq|hi
      · exact hj (mem_insert_of_mem ((mem_neighborFinset G c j).mpr (eq ▸ ij)))
      · exact no ⟨i,hi,j,hj,ij⟩
    have inc (t : V) : t∈S := by
      have reach := (G.reachable_iff_reflTransGen c t).mp (con c t)
      induction reach with
      | refl => exact mem_insert_self c N
      | tail _ ij ih => exact close _ _ ih ij
    exact hout (inc out)
  obtain ⟨d,hd,e,he,de⟩ := cross
  have card : (N.erase d).card=2 := by rw [card_erase_of_mem hd]; simp [N,dc]
  have one : 1<(N.erase d).card := by rw [card]; decide
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp one
  obtain ⟨ad,an⟩ := mem_erase.mp ha
  obtain ⟨bd,bn⟩ := mem_erase.mp hb
  have ac : a≠c := fun x=>cn (x ▸ an)
  have bc : b≠c := fun x=>cn (x ▸ bn)
  have dd : d≠c := fun x=>cn (x ▸ hd)
  have ce : c≠e := fun x=>he (x ▸ mem_insert_self c N)
  have ae : a≠e := fun x=>he (x ▸ mem_insert_of_mem an)
  have be : b≠e := fun x=>he (x ▸ mem_insert_of_mem bn)
  have de' : d≠e := de.ne
  let L : List V := [c,a,b,d,e]
  have noDup : L.Nodup := by simp [L,ac.symm,bc.symm,dd.symm,ce,ab,ad,ae,bd,be,de']
  let E : Fin 5 ↪ V :=
    ⟨fun i=>L[i.val]'(by simpa [L] using i.isLt),by
      intro i j h
      exact List.nodup_iff_injective_getElem.mp noDup h⟩
  have forward (i j : Fin 5) (h : forwardFork i j) : G.Adj (E i) (E j) := by
    unfold forwardFork at h
    rcases h with ⟨hi,hj|hj|hj⟩|⟨hi,hj⟩
    · have h0 : i=0 := Fin.ext hi
      have h1 : j=1 := Fin.ext hj
      rw [h0,h1]
      exact (mem_neighborFinset G c a).mp an
    · have h0 : i=0 := Fin.ext hi
      have h1 : j=2 := Fin.ext hj
      rw [h0,h1]
      exact (mem_neighborFinset G c b).mp bn
    · have h0 : i=0 := Fin.ext hi
      have h1 : j=3 := Fin.ext hj
      rw [h0,h1]
      exact (mem_neighborFinset G c d).mp hd
    · have h0 : i=3 := Fin.ext hi
      have h1 : j=4 := Fin.ext hj
      rw [h0,h1]
      exact de
  refine ⟨E,fun i j h=>?_⟩
  rcases h with h|h
  · exact forward i j h
  · exact (forward j i h).symm

theorem connected_degree_three_lap_gap (con : G.Connected) (size : 5≤Fintype.card V)
    (c : V) (dc : G.degree c=3) (s : ℝ)
    (bound : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤s) :
    (25:ℝ)/6≤s := by
  obtain ⟨e,he⟩ := has_fork_of_connected_degree_three G con size c dc
  exact fork_lap_bound G e he s bound

#print axioms connected_degree_three_lap_gap
end LapComplement
