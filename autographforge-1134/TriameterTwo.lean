import CographDistances
import Mathlib.Combinatorics.SimpleGraph.Diam

/-! The triameter of any connected diameter-two graph is determined by
the largest number of absent edges on a triple. -/
namespace DiameterTwo
open Finset SimpleGraph CographDistances
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

variable {V : Type*} (G : SimpleGraph V)

def Small : Prop := ∀a b,G.dist a b≤2
def Nonedge : Prop := ∃a b,a≠b ∧ ¬G.Adj a b
def DoubleNonedge : Prop := ∃a b c,a≠b ∧ a≠c ∧ b≠c ∧ ¬G.Adj a b ∧ ¬G.Adj a c
def TripleIndependent : Prop :=
  ∃a b c,a≠b ∧ a≠c ∧ b≠c ∧ ¬G.Adj a b ∧ ¬G.Adj a c ∧ ¬G.Adj b c

theorem dist_two_iff (conn : G.Connected) (sm : Small G) {a b : V} :
    G.dist a b=2 ↔ a≠b ∧ ¬G.Adj a b := by
  have B := sm a b
  have z := conn.dist_eq_zero_iff (u:=a) (v:=b)
  have o := G.dist_eq_one_iff_adj (u:=a) (v:=b)
  constructor
  · intro h
    exact ⟨fun e=>by have q:=z.mpr e; omega,fun e=>by have q:=o.mpr e; omega⟩
  · rintro ⟨a,b⟩
    have e := mt z.mp a
    have f := mt o.mp b
    omega

private theorem score_upper (sm : Small G) :
    BddAbove {n | ∃ a b c, CographDistances.triScore G a b c=n} := by
  refine ⟨6,?_⟩
  rintro n ⟨a,b,c,rfl⟩
  unfold CographDistances.triScore
  have p := sm a b
  have q := sm b c
  have r := sm a c
  omega

theorem attained [Nonempty V] (sm : Small G) :
    ∃ a b c,CographDistances.triScore G a b c=CographDistances.triameter G := by
  obtain ⟨a⟩ := ‹Nonempty V›
  exact Nat.sSup_mem (s:={n | ∃ a b c, CographDistances.triScore G a b c=n})
    ⟨_,a,a,a,rfl⟩ (score_upper G sm)

theorem score_le_triameter (sm : Small G) (a b c : V) :
    CographDistances.triScore G a b c≤CographDistances.triameter G :=
  le_csSup (score_upper G sm) ⟨a,b,c,rfl⟩

theorem tri_le_six [Nonempty V] (sm : Small G) : CographDistances.triameter G≤6 := by
  obtain ⟨a,b,c,q⟩ := attained G sm
  rw [←q]
  unfold CographDistances.triScore
  have p := sm a b
  have r := sm b c
  have s := sm a c
  omega

theorem five_iff (conn : G.Connected) (sm : Small G) :
    5≤CographDistances.triameter G ↔ DoubleNonedge G := by
  let : Nonempty V := conn.nonempty
  constructor
  · intro five
    obtain ⟨a,b,c,h⟩ := attained G sm
    unfold CographDistances.triScore at h
    have A := sm a b
    have B := sm a c
    have C := sm b c
    have branch : (G.dist a b=2 ∧ G.dist a c=2) ∨
        (G.dist a b=2 ∧ G.dist b c=2) ∨ (G.dist a c=2 ∧ G.dist b c=2) := by omega
    rcases branch with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
    · obtain ⟨ab,hb⟩ := (dist_two_iff G conn sm).mp u
      obtain ⟨ac,hc⟩ := (dist_two_iff G conn sm).mp v
      have bc : b≠c := by
        intro e
        subst c
        have s : G.dist b b=0 := by simp
        omega
      exact ⟨a,b,c,ab,ac,bc,hb,hc⟩
    · have hba : G.dist b a=2 := by rw [dist_comm]; exact u
      obtain ⟨ba,ha⟩ := (dist_two_iff G conn sm).mp hba
      obtain ⟨bc,hc⟩ := (dist_two_iff G conn sm).mp v
      have ac : a≠c := by
        intro e
        subst c
        have s : G.dist a a=0 := by simp
        omega
      exact ⟨b,a,c,ba,bc,ac,ha,hc⟩
    · have hca : G.dist c a=2 := by rw [dist_comm]; exact u
      have hcb : G.dist c b=2 := by rw [dist_comm]; exact v
      obtain ⟨ca,ha⟩ := (dist_two_iff G conn sm).mp hca
      obtain ⟨cb,hb⟩ := (dist_two_iff G conn sm).mp hcb
      have ab : a≠b := by
        intro e
        subst b
        have s : G.dist a a=0 := by simp
        omega
      exact ⟨c,a,b,ca,cb,ab,ha,hb⟩
  · rintro ⟨a,b,c,ab,ac,bc,eb,ec⟩
    have h := score_le_triameter G sm a b c
    unfold CographDistances.triScore at h
    rw [(dist_two_iff G conn sm).mpr ⟨ab,eb⟩,(dist_two_iff G conn sm).mpr ⟨ac,ec⟩] at h
    have ne : G.dist b c≠0 := mt conn.dist_eq_zero_iff.mp bc
    omega

theorem six_iff (conn : G.Connected) (sm : Small G) :
    CographDistances.triameter G=6 ↔ TripleIndependent G := by
  let : Nonempty V := conn.nonempty
  constructor
  · intro six
    obtain ⟨a,b,c,q⟩ := attained G sm
    rw [six] at q
    unfold CographDistances.triScore at q
    have A := sm a b
    have B := sm a c
    have C := sm b c
    obtain ⟨ab,eb⟩ := (dist_two_iff G conn sm (a:=a) (b:=b)).mp (by omega)
    obtain ⟨ac,ec⟩ := (dist_two_iff G conn sm (a:=a) (b:=c)).mp (by omega)
    obtain ⟨bc,ed⟩ := (dist_two_iff G conn sm (a:=b) (b:=c)).mp (by omega)
    exact ⟨a,b,c,ab,ac,bc,eb,ec,ed⟩
  · rintro ⟨a,b,c,ab,ac,bc,eb,ec,ed⟩
    have q := score_le_triameter G sm a b c
    unfold CographDistances.triScore at q
    rw [(dist_two_iff G conn sm).mpr ⟨ab,eb⟩,
      (dist_two_iff G conn sm).mpr ⟨ac,ec⟩,(dist_two_iff G conn sm).mpr ⟨bc,ed⟩] at q
    exact le_antisymm (tri_le_six G sm) q

theorem complete_le_three [Nonempty V] (sm : Small G)
    (complete : ∀ a b,a≠b → G.Adj a b) : CographDistances.triameter G≤3 := by
  have tiny (a b : V) : G.dist a b≤1 := by
    by_cases h : a=b
    · rw [h]; simp
    · exact (G.dist_eq_one_iff_adj.mpr (complete a b h)).le
  obtain ⟨a,b,c,q⟩ := attained G sm
  rw [←q]
  unfold CographDistances.triScore
  have A := tiny a b
  have B := tiny b c
  have C := tiny a c
  omega

theorem dense_le_four [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (conn : G.Connected) (sm : Small G) (deg : ∀a,Fintype.card V≤G.degree a+2) :
    CographDistances.triameter G≤4 := by
  by_contra! h
  obtain ⟨a,b,c,ab,ac,bc,eb,ec⟩ := (five_iff G conn sm).mp (by omega)
  have sub : G.neighborFinset a⊆(univ : Finset V)\{a,b,c} := by
    intro x e
    have ad := (G.mem_neighborFinset a x).mp e
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨ad.ne.symm,fun h=>eb (h ▸ ad),fun h=>ec (h ▸ ad)⟩
  have card := card_le_card sub
  have q := card_sdiff_add_card_eq_card (subset_univ ({a,b,c}:Finset V))
  have C : ({a,b,c}:Finset V).card=3 := card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩
  rw [card_univ,C] at q
  rw [card_neighborFinset_eq_degree] at card
  have p := deg a
  omega

private theorem third_vertex [Fintype V] [DecidableEq V] (n : 3≤Fintype.card V)
    {a b : V} (ab : a≠b) : ∃ c : V,c≠a ∧ c≠b := by
  by_contra no
  have E : (univ : Finset V)⊆{a,b} := by
    intro x _
    by_contra e
    simp at e
    exact no ⟨x,e.1,e.2⟩
  have C := card_le_card E
  rw [card_univ,card_pair ab] at C
  omega

theorem four_iff [Fintype V] [DecidableEq V] (n : 3≤Fintype.card V)
    (conn : G.Connected) (sm : Small G) :
    4≤CographDistances.triameter G ↔ Nonedge G := by
  let : Nonempty V := conn.nonempty
  constructor
  · intro h
    by_contra no
    have comp (a b : V) (ne : a≠b) : G.Adj a b := by
      by_contra e
      exact no ⟨a,b,ne,e⟩
    have bound := complete_le_three G sm comp
    omega
  · rintro ⟨a,b,ab,e⟩
    obtain ⟨c,ca,cb⟩ := third_vertex n ab
    have h := score_le_triameter G sm a b c
    unfold CographDistances.triScore at h
    rw [(dist_two_iff G conn sm).mpr ⟨ab,e⟩] at h
    have za : G.dist a c≠0 := mt conn.dist_eq_zero_iff.mp ca.symm
    have zb : G.dist b c≠0 := mt conn.dist_eq_zero_iff.mp cb.symm
    omega

theorem exact_triameter [Fintype V] [DecidableEq V] (n : 3≤Fintype.card V)
    (conn : G.Connected) (sm : Small G) :
    CographDistances.triameter G =
      if TripleIndependent G then 6 else if DoubleNonedge G then 5 else if Nonedge G then 4 else 3 := by
  classical
  let : Nonempty V := conn.nonempty
  have h3 : 3≤CographDistances.triameter G := by
    obtain ⟨a⟩ := conn.nonempty
    have E : ∃ b : V,b≠a := by
      by_contra no
      have A : (univ : Finset V)⊆{a} := by
        intro x _
        by_contra h
        exact no ⟨x,fun ne=>h (mem_singleton.mpr ne)⟩
      have C := card_le_card A
      rw [card_univ,card_singleton] at C
      omega
    obtain ⟨b,ba⟩ := E
    obtain ⟨c,ca,cb⟩ := third_vertex n ba.symm
    have q := score_le_triameter G sm a b c
    unfold CographDistances.triScore at q
    have A : G.dist a b≠0 := mt conn.dist_eq_zero_iff.mp ba.symm
    have B : G.dist a c≠0 := mt conn.dist_eq_zero_iff.mp ca.symm
    have C : G.dist b c≠0 := mt conn.dist_eq_zero_iff.mp cb.symm
    omega
  by_cases six : TripleIndependent G
  · rw [if_pos six]
    exact (six_iff G conn sm).mpr six
  · rw [if_neg six]
    have no6 := mt (six_iff G conn sm).mp six
    have lim := tri_le_six G sm
    by_cases five : DoubleNonedge G
    · rw [if_pos five]
      have h := (five_iff G conn sm).mpr five
      omega
    · rw [if_neg five]
      have no5 := mt (five_iff G conn sm).mp five
      by_cases four : Nonedge G
      · rw [if_pos four]
        have h := (four_iff G n conn sm).mpr four
        omega
      · rw [if_neg four]
        have no4 := mt (four_iff G n conn sm).mp four
        omega

#print axioms exact_triameter
#print axioms five_iff
#print axioms six_iff
#print axioms dense_le_four
end DiameterTwo
