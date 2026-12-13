import WalkCollisions

/-!
# From two possible lengths at each visit to a single simple cycle

The input gives the two walks realizing a turn in each component. It allows
equal costs (a singleton), and requires a different label at each visit.
-/
namespace Erdos64.Rim
open Finset SimpleGraph

def units (gap : ℕ → ℕ) (s : Finset ℕ) := s.filter fun i => gap i = 1

/-- If no increment exceeds one plus the number of unit increments, the
subset sums fill the interval. The witness specifies exactly which visits
take the longer path. -/
theorem fill (gap : ℕ → ℕ) (s : Finset ℕ)
    (cap : ∀ i ∈ s, gap i ≤ #(units gap s)+1)
    (t : ℕ) (ht : t ≤ ∑ i ∈ s, gap i) :
    ∃ z ⊆ s, ∑ i ∈ z, gap i = t := by
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨u,hu⟩ := hn
      obtain ⟨j,hj,big⟩ := exists_max_image s gap ⟨u,hu⟩
      have small : ∀ i ∈ s.erase j, gap i ≤ #(units gap (s.erase j))+1 := by
        intro i hi
        have his := (mem_erase.mp hi).2
        by_cases he : gap j ≤ 1
        · exact (big i his).trans (by omega)
        have sub : units gap s ⊆ units gap (s.erase j) := by
          intro v hv
          obtain ⟨hvs,hv1⟩ := mem_filter.mp hv
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨by rintro rfl; omega,hvs⟩,hv1⟩
        exact (cap i his).trans (Nat.add_le_add_right (card_le_card sub) 1)
      have spread : gap j ≤ (∑ i ∈ s.erase j, gap i) + 1 := by
        by_cases he : gap j ≤ 1
        · omega
        have sub : units gap s ⊆ s.erase j := by
          intro v hv
          obtain ⟨hvs,hv1⟩ := mem_filter.mp hv
          exact mem_erase.mpr ⟨by rintro rfl; omega,hvs⟩
        have eq : ∑ i ∈ units gap s, gap i = #(units gap s) := by
          rw [sum_congr rfl (show ∀ i ∈ units gap s, gap i = 1 from
            fun i hi => (mem_filter.mp hi).2),sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
        have hh := sum_le_sum_of_subset sub (f := gap)
        rw [eq] at hh
        exact (cap j hj).trans (Nat.add_le_add_right hh 1)
      have recu := ih _ (erase_ssubset hj) small
      by_cases low : t ≤ ∑ i ∈ s.erase j, gap i
      · obtain ⟨z,hz,he⟩ := recu t low
        exact ⟨z,hz.trans (erase_subset _ _),he⟩
      rw [← sum_erase_add _ _ hj] at ht
      obtain ⟨z,hz,he⟩ := recu (t-gap j) (by omega)
      have hjz : j ∉ z := fun f => (mem_erase.mp (hz f)).1 rfl
      exact ⟨insert j z,insert_subset hj (hz.trans (erase_subset _ _)),
        by rw [sum_insert hjz,he]; omega⟩
    · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at ht
      exact ⟨∅,empty_subset _,by rw [sum_empty]; omega⟩

variable {V Q : Type*} {G : SimpleGraph V}

/-- One incoming link followed by a simple path in a single room. -/
def Leg (G : SimpleGraph V) (room : V → Q) (label : Q) (x y : V) (n : ℕ) :=
  ∃ p : G.Walk x y, p.length = n ∧ p.support.tail.Nodup ∧
    ∀ v ∈ p.support.tail, room v = label

variable (room : V → Q) (label : ℕ → Q) (port : ℕ → V) (base gap : ℕ → ℕ)

/-- An indexed arc with distinct vertices gives a simple walk inside one room. -/
theorem arc (f : ℕ → V) (x : Q) (n : ℕ)
    (edges : ∀ i < n, G.Adj (f i) (f (i+1)))
    (inside : ∀ i ≤ n, room (f i) = x)
    (inj : ∀ i j, i < j → j ≤ n → f i ≠ f j) :
    ∃ p : G.Walk (f 0) (f n), p.length = n ∧ p.support.Nodup ∧
      ∀ v ∈ p.support, ∃ i ≤ n, f i = v ∧ room v = x := by
  induction n generalizing f with
  | zero =>
    refine ⟨.nil,rfl,by simp,?_⟩
    intro v hv
    simp only [Walk.support_nil,List.mem_singleton] at hv
    subst v
    exact ⟨0,le_rfl,rfl,inside 0 le_rfl⟩
  | succ n ih =>
    obtain ⟨p,hp,hn,hr⟩ := ih (fun i => f (i+1)) (fun i hi => edges _ (by omega))
      (fun i hi => inside _ (by omega)) (fun i j hij hj => inj _ _ (by omega) (by omega))
    refine ⟨.cons (edges 0 (by omega)) p,by rw [Walk.length_cons,hp],?_,?_⟩
    · rw [Walk.support_cons,List.nodup_cons]
      refine ⟨fun h => ?_,hn⟩
      obtain ⟨i,hi,he,_⟩ := hr _ h
      exact inj 0 (i+1) (by omega) (by omega) he.symm
    · intro v hv
      rw [Walk.support_cons,List.mem_cons] at hv
      rcases hv with rfl|hv
      · exact ⟨0,by omega,rfl,inside _ (by omega)⟩
      obtain ⟨i,hi,he,hs⟩ := hr _ hv
      exact ⟨i+1,by omega,he,hs⟩

/-- The ports are 0 and d in a cyclic listing of q vertices. Either
direction along the rim is allowed, including at a noncubic vertex. -/
theorem rim (x : Q) (f : ℕ → V) (q d : ℕ) (hd : 0 < d) (hlt : d < q)
    (edges : ∀ i < q, G.Adj (f i) (f (i+1)))
    (inside : ∀ i < q, room (f i) = x)
    (inj : ∀ i j, i < j → j < q → f i ≠ f j)
    (eq : f q = f 0) {z : V} (link : G.Adj z (f 0)) :
    Leg G room x z (f d) (1+d) ∧ Leg G room x z (f d) (1+(q-d)) := by
  obtain ⟨p,hp,hn,hs⟩ := arc room f x d (fun i hi => edges _ (by omega))
    (fun i hi => inside _ (by omega)) (fun i j hij hj => inj _ _ hij (by omega))
  have in2 (i) (hi : i ≤ q-d) : room (f (d+i)) = x := by
    by_cases he : d+i = q
    · rw [he,eq]; exact inside _ (by omega)
    exact inside _ (by omega)
  have inj2 (i j) (hij : i < j) (hj : j ≤ q-d) : f (d+i) ≠ f (d+j) := by
    by_cases he : d+j = q
    · rw [he,eq]
      exact (inj 0 _ (by omega) (by omega)).symm
    exact inj _ _ (by omega) (by omega)
  obtain ⟨r,hr,hn',hs'⟩ := arc room (fun i => f (d+i)) x (q-d)
    (fun i hi => edges (d+i) (by omega)) in2 inj2
  have eq2 : f (d+(q-d)) = f 0 := by rw [show d+(q-d)=q by omega,eq]
  let t := r.reverse.copy eq2 (by simp : f (d+0) = f d)
  constructor
  · refine ⟨.cons link p,by rw [Walk.length_cons,hp,add_comm],hn,?_⟩
    intro v hv
    obtain ⟨_,_,_,he⟩ := hs v hv
    exact he
  · refine ⟨.cons link t,?_,?_,?_⟩
    · simp only [Walk.length_cons,t,Walk.length_copy,Walk.length_reverse,hr,add_comm]
    · change t.support.Nodup
      simpa only [t,Walk.support_copy,Walk.support_reverse,List.nodup_reverse] using hn'
    · intro v hv
      change v ∈ t.support at hv
      simp only [t,Walk.support_copy,Walk.support_reverse,List.mem_reverse] at hv
      obtain ⟨_,_,_,he⟩ := hs' v hv
      exact he

/-- The two choices at one turn have the same endpoints. -/
def Choices (G : SimpleGraph V) (n : ℕ) :=
  ∀ i < n, Leg G room (label i) (port i) (port (i+1)) (base i) ∧
    Leg G room (label i) (port i) (port (i+1)) (base i + gap i)

theorem build (z : Finset ℕ) (n : ℕ)
    (choices : Choices room label port base gap G n)
    (distinct : ∀ i j, i < j → j < n → label i ≠ label j) :
    ∃ p : G.Walk (port 0) (port n),
      p.length = (∑ i ∈ range n, base i) + (∑ i ∈ range n, if i ∈ z then gap i else 0) ∧
      p.support.tail.Nodup ∧ ∀ v ∈ p.support.tail, ∃ i < n, room v = label i := by
  induction n with
  | zero => exact ⟨.nil,by simp⟩
  | succ n ih =>
    obtain ⟨p,hp,hpn,hpr⟩ := ih (fun i hi => choices i (by omega))
      (fun i j hij hj => distinct i j hij (by omega))
    have leg : Leg G room (label n) (port n) (port (n+1))
        (base n + if n ∈ z then gap n else 0) := by
      split
      · exact (choices n (by omega)).2
      · rw [add_zero]; exact (choices n (by omega)).1
    obtain ⟨q,hq,hqn,hqr⟩ := leg
    refine ⟨p.append q,?_,?_,?_⟩
    · rw [Walk.length_append,hp,hq,sum_range_succ,sum_range_succ]
      omega
    · rw [Walk.tail_support_append,List.nodup_append]
      refine ⟨hpn,hqn,List.disjoint_left.mpr ?_⟩
      intro v hv hw
      obtain ⟨i,hi,he⟩ := hpr v hv
      exact distinct i n hi (by omega) (he.symm.trans (hqr v hw))
    · intro v hv
      rw [Walk.tail_support_append,List.mem_append] at hv
      rcases hv with hv | hv
      · obtain ⟨i,hi,he⟩ := hpr v hv
        exact ⟨i,by omega,he⟩
      · exact ⟨n,by omega,hqr v hv⟩

/-- A cyclic chain with disjoint room labels lifts to a single simple cycle
of the requested length, with no requirement that every gadget be cubic. -/
theorem lift_cycle (n L : ℕ) (hl : 3 ≤ L)
    (choices : Choices room label port base gap G n)
    (distinct : ∀ i j, i < j → j < n → label i ≠ label j)
    (loop : port n = port 0)
    (cap : ∀ i < n, gap i ≤ #(units gap (range n))+1)
    (lo : ∑ i ∈ range n, base i ≤ L)
    (hi : L ≤ (∑ i ∈ range n, base i) + ∑ i ∈ range n, gap i) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = L := by
  obtain ⟨z,hz,he⟩ := fill gap (range n) (fun i h => cap i (mem_range.mp h))
    (L - ∑ i ∈ range n, base i) (by omega)
  obtain ⟨p,hp,hpn,_⟩ := build room label port base gap z n choices distinct
  have eq : (range n).filter (· ∈ z) = z := by
    ext i
    exact mem_filter.trans ⟨And.right,fun h => ⟨hz h,h⟩⟩
  rw [← sum_filter,eq,he] at hp
  let q := p.copy rfl loop
  have hq : q.length = L := by simp only [q,Walk.length_copy]; omega
  have hn : q.support.tail.Nodup := by simpa only [q,Walk.support_copy] using hpn
  exact ⟨_,q,Walks.close q (by omega) hn,hq⟩

/-- Sum the doubled midpoint errors of several pieces of the same target
cost. The midpoint inputs are multiplied by four to use natural numbers. -/
theorem band (n R N M : ℕ) (mid : ℕ → ℕ) (hl : 3 ≤ R*N)
    (choices : Choices room label port base gap G n)
    (distinct : ∀ i j, i < j → j < n → label i ≠ label j)
    (loop : port n = port 0)
    (cap : ∀ i < n, gap i + 2 ≤ M)
    (ones : M ≤ #(units gap (range n)) + 3)
    (width : (M+2)*N ≤ ∑ i ∈ range n, gap i)
    (total : ∑ i ∈ range N, mid i =
       4*(∑ i ∈ range n, base i) + 2*(∑ i ∈ range n, gap i))
    (localBound : ∀ i < N, mid i ≤ 4*R + 2*(M+2) ∧ 4*R ≤ mid i + 2*(M+2)) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = R*N := by
  have h1 := sum_le_sum (s := range N) (f := mid) (g := fun _ => 4*R + 2*(M+2))
    (fun i hi => (localBound i (mem_range.mp hi)).1)
  have h2 := sum_le_sum (s := range N) (f := fun _ => 4*R) (g := fun i => mid i + 2*(M+2))
    (fun i hi => (localBound i (mem_range.mp hi)).2)
  rw [total,sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at h1
  rw [sum_add_distrib,total,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,
    Nat.cast_id] at h2
  apply lift_cycle room label port base gap n _ hl choices distinct loop
  · intro i hi; have := cap i hi; omega
  · linarith
  · linarith

/-- If an unmarked stop of cost R is missed, the last portion beginning
at cost at least R-T must see its unique mark far from its first vertex.
Index zero is the first position of that last portion. -/
theorem rare_stop (R T m : ℕ) (large : 2*m < T)
    (marked : ℕ → Prop) (cost : ℕ → ℕ)
    (lo : R ≤ cost 0 + T) (hi : cost 0 + T ≤ R + m)
    (inc : ∀ i, cost i + 1 ≤ cost (i+1) ∧ cost (i+1) ≤ cost i + 1 + m)
    (plain : ∀ i, ¬ marked i → cost (i+1) = cost i + 1)
    (alone : ∀ i j, i < j → j ≤ T → marked i → ¬ marked j)
    (miss : ∀ i ≤ T, cost i = R → marked i) :
    ∃ i ≤ T, T ≤ i + 2*m ∧ marked i := by
  classical
  have grow (i : ℕ) : cost 0 + i ≤ cost i := by
    induction i with
    | zero => simp
    | succ i ih => have := inc i; omega
  have ex : ∃ i, R ≤ cost i := ⟨T,by have := grow T; omega⟩
  let n := Nat.find ex
  have en : R ≤ cost n := Nat.find_spec ex
  have hn : n ≤ T := Nat.find_min' ex (by have := grow T; omega)
  have early (i : ℕ) (lt : i < n) : cost i < R :=
    lt_of_not_ge (Nat.find_min ex lt)
  have pick : ∃ i ≤ T, marked i ∧ R ≤ cost i + m := by
    by_cases e : cost n = R
    · exact ⟨n,hn,miss n hn e,by omega⟩
    have lt : n-1 < n := by
      have : n ≠ 0 := by intro eq; rw [eq] at en; omega
      omega
    have h1 := early _ lt
    have h2 := inc (n-1)
    rw [show n-1+1=n by omega] at h2
    refine ⟨n-1,by omega,?_,by omega⟩
    by_contra bad
    have hh := plain _ bad
    rw [show n-1+1=n by omega] at hh
    omega
  obtain ⟨i,hit,hm,he⟩ := pick
  have exactCost (j : ℕ) (hj : j ≤ i) : cost j = cost 0 + j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have un : ¬ marked j := fun h => alone j i (by omega) hit h hm
      rw [plain j un,ih (by omega)]
      omega
  exact ⟨i,hit,by have := exactCost i le_rfl; omega,hm⟩

end Erdos64.Rim

#print axioms Erdos64.Rim.rim
#print axioms Erdos64.Rim.fill
#print axioms Erdos64.Rim.lift_cycle
#print axioms Erdos64.Rim.band
#print axioms Erdos64.Rim.rare_stop
