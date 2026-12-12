import BinaryReduction

/-!
# Reducing the finite Erdős 64 hypothesis to the connected search

Keep nonempty induced subgraphs with total deficit one or two. If such
a subgraph is disconnected, one side of an empty cut still has positive
deficit. Removing a leaf changes the deficit from two to one, and removing
a degree-two vertex at deficit one changes it to two. The minimal graph
therefore belongs to the precise connected class tested by enumeration.
-/

namespace Erdos64
open Finset
open scoped Classical
noncomputable section
variable {V : Type}

/-- Every nontrivial cut of s has an edge across it. -/
def ConnectedOn (s : Finset V) (E : V → V → Prop) : Prop :=
  ∀ u ⊂ s, u.Nonempty → ∃ x ∈ u, ∃ y ∈ s \ u, E x y

/-- Ordinary cycles of any of the three lengths checked by the search. -/
def ShortCycle (s : Finset V) (E : V → V → Prop) : Prop :=
  ∃ n : ℕ, (n = 4 ∨ n = 8 ∨ n = 16) ∧ ∃ x : Fin n → V,
    Function.Injective x ∧ ∀ i, x i ∈ s ∧ E (x i) (x (succC i))

/-- Finite search hypothesis. The degree conditions force precisely
two degree-two vertices, with every other vertex cubic. -/
def ConnectedSearch (N : ℕ) : Prop :=
  ∀ (V : Type) (s : Finset V) (E : V → V → Prop),
    4 ≤ #s → #s % 2 = 0 → #s ≤ N →
    (∀ a, ¬ E a a) → (∀ a b, E a b → E b a) → ConnectedOn s E →
    (∀ a ∈ s, 2 ≤ degree s E a ∧ degree s E a ≤ 3) →
    (∑ a ∈ s, degree s E a) + 2 = #s * 3 → ShortCycle s E

private theorem short_power {s : Finset V} {E : V → V → Prop}
    (h : ShortCycle s E) : HasPowerCycle s E := by
  obtain ⟨n,hn,x,hx,he⟩ := h
  rcases hn with rfl | rfl | rfl
  · exact ⟨4,2,by decide,rfl,x,hx,he⟩
  · exact ⟨8,3,by decide,rfl,x,hx,he⟩
  · exact ⟨16,4,by decide,rfl,x,hx,he⟩

private theorem extend_short {s u : Finset V} {E : V → V → Prop} (hu : u ⊆ s)
    (h : ShortCycle u E) : ShortCycle s E := by
  obtain ⟨n,hn,x,hx,he⟩ := h
  exact ⟨n,hn,x,hx,fun i => ⟨hu (he i).1,(he i).2⟩⟩

private def degSum (s : Finset V) (E : V → V → Prop) := ∑ a ∈ s, degree s E a

private theorem after_erase {s : Finset V} {E : V → V → Prop}
    (hi : ∀ a, ¬ E a a) (hs : ∀ a b, E a b → E b a) {a : V} (ha : a ∈ s) :
    degSum (s.erase a) E + 2 * degree s E a = degSum s E := by
  have step (v : V) :
      degree s E v = (if E a v then 1 else 0) + degree (s.erase a) E v := by
    simp only [degree,card_filter]
    rw [← add_sum_erase s _ ha]
    by_cases h : E a v
    · rw [if_pos h, if_pos (hs a v h)]
    · rw [if_neg h, if_neg (fun hv => h (hs _ _ hv))]
  have at_a := step a
  rw [if_neg (hi a), Nat.zero_add] at at_a
  have e := sum_congr (s₁ := s) rfl (fun v _ => step v)
  rw [sum_add_distrib, ← card_filter, ← add_sum_erase s (degree (s.erase a) E) ha, ← at_a] at e
  change degSum s E = degree s E a + (degree s E a + degSum (s.erase a) E) at e
  omega

private theorem handshaking {E : V → V → Prop}
    (hi : ∀ a, ¬ E a a) (hs : ∀ a b, E a b → E b a) (s : Finset V) :
    degSum s E % 2 = 0 := by
  induction s using Finset.induction_on with
  | empty => simp [degSum]
  | @insert a s ha ih =>
    have h := after_erase hi hs (mem_insert_self a s)
    rw [erase_insert ha] at h
    omega

private theorem inherited {s u : Finset V} {E : V → V → Prop}
    (hd : ∀ a ∈ s, degree s E a ≤ 3) (hu : u ⊆ s) :
    ∀ a ∈ u, degree u E a ≤ 3 := by
  intro a ha
  exact (card_le_card (filter_subset_filter _ hu)).trans (hd a (hu ha))

private theorem total_upper {s : Finset V} {E : V → V → Prop}
    (hd : ∀ a ∈ s, degree s E a ≤ 3) : degSum s E ≤ #s * 3 := by
  have h := sum_mono_nat (s := s) (f := degree s E) (g := fun _ => 3) hd
  rw [sum_const_nat (m := 3) (fun _ _ => rfl)] at h
  exact h

private theorem vertex_upper {s : Finset V} {E : V → V → Prop}
    (hd : ∀ a ∈ s, degree s E a ≤ 3) {a : V} (ha : a ∈ s) :
    degSum s E + 3 ≤ #s * 3 + degree s E a := by
  have h := sum_mono_nat (s := s.erase a) (f := degree s E) (g := fun _ => 3)
    (fun x hx => hd x (mem_of_mem_erase hx))
  rw [sum_const_nat (m := 3) (fun _ _ => rfl),card_erase_of_mem ha] at h
  have := card_pos.mpr ⟨a,ha⟩
  unfold degSum
  rw [← add_sum_erase s _ ha]
  omega

private theorem cut_sum {s u : Finset V} {E : V → V → Prop}
    (hs : ∀ a b, E a b → E b a) (hu : u ⊆ s)
    (hcut : ∀ x ∈ u, ∀ y ∈ s \ u, ¬ E x y) :
    degSum (s \ u) E + degSum u E = degSum s E := by
  have l (a : V) (ha : a ∈ s \ u) : degree (s \ u) E a = degree s E a := by
    apply congrArg Finset.card
    ext b
    simp only [mem_filter,mem_sdiff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,
      fun h => ⟨⟨h.1,fun hb => hcut b hb a ha (hs a b h.2)⟩,h.2⟩⟩
  have r (a : V) (ha : a ∈ u) : degree u E a = degree s E a := by
    apply congrArg Finset.card
    ext b
    simp only [mem_filter]
    refine ⟨fun h => ⟨hu h.1,h.2⟩,fun h => ⟨?_,h.2⟩⟩
    by_contra hb
    exact hcut a ha b (mem_sdiff.mpr ⟨h.1,hb⟩) h.2
  unfold degSum
  rw [sum_congr rfl l, sum_congr rfl r, sum_sdiff hu]


/-- Every induced graph with positive total deficit at most two has a
short cycle if the connected search hypothesis holds. No parity or
connectivity assumptions are needed at this stage. -/
private theorem reduce {N : ℕ} (search : ConnectedSearch N)
    (E : V → V → Prop) (hi : ∀ a, ¬ E a a) (hs : ∀ a b, E a b → E b a)
    (s : Finset V) (hsize : #s ≤ N) (hd : ∀ a ∈ s, degree s E a ≤ 3)
    (hlo : degSum s E + 1 ≤ #s * 3) (hhi : #s * 3 ≤ degSum s E + 2) :
    ShortCycle s E := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have shrink (u : Finset V) (hu : u ⊂ s)
        (hl : degSum u E + 1 ≤ #u * 3) (hh : #u * 3 ≤ degSum u E + 2) :
        ShortCycle s E := by
      exact extend_short hu.1 (ih u hu ((card_le_card hu.1).trans hsize)
        (inherited hd hu.1) hl hh)
    by_cases hcon : ConnectedOn s E
    case neg =>
      unfold ConnectedOn at hcon
      push_neg at hcon
      obtain ⟨u,hu,hne,hcut⟩ := hcon
      have hsum := cut_sum hs hu.1 hcut
      have hcard := card_sdiff_add_card_eq_card hu.1
      have hu1 := total_upper (inherited hd hu.1)
      have hu2 := total_upper (inherited hd (sdiff_subset : s \ u ⊆ s))
      by_cases h : degSum u E + 1 ≤ #u * 3
      · exact shrink u hu h (by omega)
      · exact shrink (s \ u) (sdiff_ssubset hu.1 hne) (by omega) (by omega)
    by_cases hbad : ∃ a ∈ s, degree s E a < 2 ∨
        (degree s E a = 2 ∧ degSum s E + 1 = #s * 3)
    · obtain ⟨a,ha,hbad⟩ := hbad
      have h1 := vertex_upper hd ha
      have h2 := after_erase hi hs ha
      have h3 := card_erase_of_mem ha
      exact shrink (s.erase a) (erase_ssubset ha) (by omega) (by omega)
    push_neg at hbad
    have htwo : degSum s E + 2 = #s * 3 := by
      by_contra hn
      have hall (a : V) (ha : a ∈ s) : degree s E a = 3 := by
        have := hd a ha
        have := hbad a ha
        omega
      have e : degSum s E = #s * 3 := sum_const_nat hall
      omega
    have heven : #s % 2 = 0 := by
      have := handshaking hi hs s
      omega
    have hmin : 4 ≤ #s := by
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #s by omega)
      have hsub : s.filter (E a) ⊆ s.erase a := by
        intro b hb
        obtain ⟨hb,he⟩ := mem_filter.mp hb
        exact mem_erase.mpr ⟨fun e => hi a (e ▸ he), hb⟩
      have hm : 2 ≤ degree s E a := (hbad a ha).1
      have hcard := hm.trans (card_le_card hsub)
      rw [card_erase_of_mem ha] at hcard
      omega
    exact search V s E hmin heven hsize hi hs hcon
      (fun a ha => ⟨(hbad a ha).1, hd a ha⟩) htwo

/-- The connected minimum-degree-two check covers collisions and
disconnected auxiliary graphs in the suppression theorem. -/
theorem connected_exclusion {N : ℕ} (search : ConnectedSearch N) :
    Exclusion 2 N := by
  intro V s E _ _ hsize hi hs hd hsum
  change degSum s E + 2 = #s * 3 at hsum
  exact short_power (reduce search E hi hs s hsize hd (by omega) hsum.ge)

variable [Fintype V] [Nonempty V]

theorem connected_bipartite_bound {t : ℕ} (he : t % 2 = 0)
    (hdiv : ¬ (2*t ∣ 2^(2*t-1))) (search : ConnectedSearch (t-2))
    (E : V → V → Prop) (hs : ∀ v w, E v w → E w v)
    (hbi : Bipartite E) (hd : ∀ v, degree univ E v = 3)
    (hfree : ¬ HasPowerCycle univ E) : 4*t ≤ Fintype.card V :=
  bipartite_bound he hdiv (connected_exclusion search) E hs hbi hd hfree

theorem connected_bipartite_136 (search : ConnectedSearch 32)
    (E : V → V → Prop) (hs : ∀ v w, E v w → E w v)
    (hbi : Bipartite E) (hd : ∀ v, degree univ E v = 3)
    (hfree : ¬ HasPowerCycle univ E) : 136 ≤ Fintype.card V :=
  ordinary_bipartite_136 (connected_exclusion search) E hs hbi hd hfree

theorem connected_bipartite_144 (search : ConnectedSearch 34)
    (E : V → V → Prop) (hs : ∀ v w, E v w → E w v)
    (hbi : Bipartite E) (hd : ∀ v, degree univ E v = 3)
    (hfree : ¬ HasPowerCycle univ E) : 144 ≤ Fintype.card V :=
  ordinary_bipartite_144 (connected_exclusion search) E hs hbi hd hfree

#print axioms connected_exclusion
#print axioms connected_bipartite_bound
#print axioms connected_bipartite_136
#print axioms connected_bipartite_144

end
end Erdos64
