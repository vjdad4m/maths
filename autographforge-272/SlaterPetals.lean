import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! AutoGraphForge normalized row 272. A core clique of size m=2k+3
with m private vertices forming a clique together with each core vertex.
These are connected chordal claw-free graphs of radius 2 and Slater number k+2. -/
namespace SlaterPetals
open Finset SimpleGraph
abbrev M (k : ℕ) := Fin (2*k+3)
abbrev V (k : ℕ) := M k ⊕ M k × M k

def adjacent {k : ℕ} : V k → V k → Prop
 | .inl i, .inl j => i ≠ j
 | .inl i, .inr (j,_) => i=j
 | .inr (i,_), .inl j => i=j
 | .inr (i,a), .inr (j,b) => i=j ∧ a≠b

instance {k : ℕ} : DecidableRel (@adjacent k) := fun x y => by
  rcases x with i|⟨i,a⟩ <;> rcases y with j|⟨j,b⟩ <;> unfold adjacent <;> infer_instance

def G (k : ℕ) : SimpleGraph (V k) where
  Adj := adjacent
  symm := ⟨fun x y h => by rcases x with i|⟨i,a⟩ <;> rcases y with j|⟨j,b⟩ <;>
                              simp only [adjacent] at * <;> grind⟩
  loopless := ⟨fun x => by rcases x with i|⟨i,a⟩ <;> simp [adjacent]⟩

instance {k : ℕ} : DecidableRel (G k).Adj := inferInstanceAs (DecidableRel (@adjacent k))

def core {k : ℕ} (x : V k) := ∃ i : M k, x=.inl i

private theorem core_clique {k : ℕ} {u v : V k} (hu : core u) (hv : core v) (hne : u≠v) :
    (G k).Adj u v := by
  obtain ⟨i,rfl⟩ := hu
  obtain ⟨j,rfl⟩ := hv
  exact fun h => hne (congrArg Sum.inl h)

private theorem petal_simplicial {k : ℕ} {x u v : V k} (hx : ¬core x)
    (hu : (G k).Adj x u) (hv : (G k).Adj x v) (hne : u≠v) : (G k).Adj u v := by
  rcases x with i|⟨i,a⟩ <;> rcases u with j|⟨j,b⟩ <;> rcases v with l|⟨l,c⟩ <;>
    simp [core,G,adjacent] at * <;> grind

def Chordal {α : Type*} (H : SimpleGraph α) : Prop :=
  ∀ n : ℕ, IsEmpty (cycleGraph (n+4) ↪g H)

theorem chordal (k : ℕ) : Chordal (G k) := by
  intro n
  constructor
  intro f
  obtain ⟨i,hi⟩ : ∃ i : Fin (n+4), ∀ j l, (cycleGraph (n+4)).Adj i j →
      (cycleGraph (n+4)).Adj i l → j≠l → (G k).Adj (f j) (f l) := by
    by_cases h : ∀ i, core (f i)
    · exact ⟨0,fun j l _ _ hn => core_clique (h j) (h l) (f.injective.ne hn)⟩
    · push Not at h
      obtain ⟨i,hi⟩ := h
      exact ⟨i,fun _ _ hj hl hn => petal_simplicial hi (f.map_rel_iff.mpr hj)
        (f.map_rel_iff.mpr hl) (f.injective.ne hn)⟩
  let a := i-1
  let b := i+1
  have ha : (cycleGraph (n+4)).Adj i a := by
    apply cycleGraph_adj.mpr; left; dsimp [a]; abel
  have hb : (cycleGraph (n+4)).Adj i b := by
    apply cycleGraph_adj.mpr; right; dsimp [b]; abel
  have hz2 : (2 : Fin (n+4)) ≠ 0 := by exact ne_of_beq_false rfl
  have hz3 : (3 : Fin (n+4)) ≠ 0 := by exact ne_of_beq_false rfl
  have hz1 : (1 : Fin (n+4)) ≠ 0 := by exact ne_of_beq_false rfl
  have hne : a ≠ b := by
    intro he
    apply hz2
    calc (2:Fin (n+4)) = b-a := by dsimp [a,b]; abel
         _ = 0 := by rw [he,sub_self]
  rcases cycleGraph_adj.mp (f.map_rel_iff.mp (hi a b ha hb hne)) with e | e
  · apply hz3
    calc (3:Fin (n+4)) = 1-(a-b) := by dsimp [a,b]; abel
         _ = 0 := by rw [e,sub_self]
  · apply hz1
    calc (1:Fin (n+4)) = (b-a)-1 := by dsimp [a,b]; abel
         _ = 0 := by rw [e,sub_self]

def ClawFree {α : Type*} (H : SimpleGraph α) : Prop :=
  ∀ x a b c, H.Adj x a → H.Adj x b → H.Adj x c → a ≠ b → a ≠ c → b ≠ c →
    H.Adj a b ∨ H.Adj a c ∨ H.Adj b c

theorem clawfree (k : ℕ) : ClawFree (G k) := by
  intro x a b c ha hb hc hab hac hbc
  by_cases hx : core x
  · obtain ⟨i,rfl⟩ := hx
    rcases a with j|⟨j,a⟩ <;> rcases b with l|⟨l,b⟩ <;> rcases c with m|⟨m,c⟩ <;>
      simp [G,adjacent] at * <;> grind
  · exact Or.inl (petal_simplicial hx ha hb hab)

private theorem core_walk (k : ℕ) (i : M k) (v : V k) :
    ∃ p : (G k).Walk (.inl i) v, p.length ≤ 2 := by
  rcases v with j|⟨j,b⟩
  · by_cases h : i=j
    · subst j; exact ⟨.nil,by simp⟩
    · exact ⟨.cons (show (G k).Adj (.inl i) (.inl j) from h) .nil,by simp⟩
  · by_cases h : i=j
    · subst j; exact ⟨.cons (show (G k).Adj (.inl i) (.inr (i,b)) from rfl) .nil,by simp⟩
    · exact ⟨.cons (show (G k).Adj (.inl i) (.inl j) from h)
              (.cons (show (G k).Adj (.inl j) (.inr (j,b)) from rfl) .nil), by simp⟩

theorem connected (k : ℕ) : (G k).Connected := by
  constructor
  intro u v
  obtain ⟨p,_⟩ := core_walk k 0 u
  obtain ⟨q,_⟩ := core_walk k 0 v
  exact ⟨p.reverse.append q⟩

noncomputable def eccentricity (k : ℕ) (x : V k) := univ.sup (fun y => (G k).dist x y)
noncomputable def radius (k : ℕ) := sInf (Set.range (eccentricity k))

theorem radius_exact (k : ℕ) : radius k = 2 := by
  apply le_antisymm
  · apply (Nat.sInf_le (Set.mem_range_self (.inl (0 : M k)))).trans
    apply Finset.sup_le
    intro v _
    obtain ⟨p,hp⟩ := core_walk k 0 v
    exact (dist_le p).trans hp
  · obtain ⟨x,hx⟩ := Nat.sInf_mem (Set.range_nonempty (eccentricity k))
    change eccentricity k x = radius k at hx
    rw [← hx]
    let i := x.elim id Prod.fst
    obtain ⟨j,hn⟩ : ∃ j : M k, i ≠ j := by
      by_cases h : i=0
      · exact ⟨1,by rw [h]; exact Fin.zero_ne_one⟩
      · exact ⟨0,h⟩
    let y : V k := .inr (j,0)
    have hne : x ≠ y := by
      rcases x with l|⟨l,a⟩ <;> simp [i,y] at *; grind
    have hnot : ¬(G k).Adj x y := by
      rcases x with l|⟨l,a⟩ <;> simp [i,y,G,adjacent] at * <;> grind
    have h0 := ((connected k).dist_eq_zero_iff).not.mpr hne
    have h1 := (dist_eq_one_iff_adj (G:=G k)).not.mpr hnot
    exact (show 2 ≤ (G k).dist x y by omega).trans (Finset.le_sup (mem_univ y))

theorem core_degree (k : ℕ) (i : M k) : (G k).degree (.inl i) = 2*(2*k+3)-1 := by
  let e : M k ↪ M k × M k := ⟨fun j => (i,j),fun _ _ h => congrArg Prod.snd h⟩
  have hn : (G k).neighborFinset (.inl i) = (univ.erase i).disjSum (univ.map e) := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    rcases x with j|⟨j,b⟩
    · simp [G,adjacent,eq_comm]
    · rw [inr_mem_disjSum,mem_map]
      change (i=j) ↔ ∃ z ∈ univ, (i,z)=(j,b)
      constructor
      · rintro rfl; exact ⟨b,mem_univ _,rfl⟩
      · rintro ⟨z,_,he⟩; exact congrArg Prod.fst he
  change ((G k).neighborFinset (.inl i)).card = _
  rw [hn,card_disjSum,card_map,card_erase_of_mem (mem_univ i)]
  simp [M]
  omega

theorem leaf_degree (k : ℕ) (i a : M k) : (G k).degree (.inr (i,a)) = 2*k+3 := by
  let e : M k ↪ M k × M k := ⟨fun j => (i,j),fun _ _ h => congrArg Prod.snd h⟩
  have hn : (G k).neighborFinset (.inr (i,a)) = ({i} : Finset _).disjSum ((univ.erase a).map e) := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    rcases x with j|⟨j,b⟩
    · simp [G,adjacent,eq_comm]
    · rw [inr_mem_disjSum,mem_map]
      change (i=j ∧ a≠b) ↔ ∃ z ∈ univ.erase a, (i,z)=(j,b)
      constructor
      · rintro ⟨rfl,hb⟩; exact ⟨b,by simp [Ne.symm hb],rfl⟩
      · rintro ⟨z,hz,he⟩
        have hzb := congrArg Prod.snd he
        exact ⟨congrArg Prod.fst he,fun hab => (mem_erase.mp hz).1 (hzb.trans hab.symm)⟩
  change ((G k).neighborFinset (.inr (i,a))).card = _
  rw [hn,card_disjSum,card_map,card_erase_of_mem (mem_univ a)]
  simp [M]
  omega

def SlaterWitness (k : ℕ) (S : Finset (V k)) : Prop :=
  Fintype.card (V k) ≤ ∑ v ∈ S, ((G k).degree v + 1)

noncomputable def slater (k : ℕ) := sInf {n | ∃ S : Finset (V k), S.card=n ∧ SlaterWitness k S}

theorem slater_exact (k : ℕ) : slater k = k+2 := by
  let e : Fin (k+2) ↪ V k :=
    ⟨fun j => .inl ⟨j.val,by have := j.isLt; omega⟩,fun _ _ h => Fin.ext (congrArg (fun z : M k => z.val) (Sum.inl.inj h))⟩
  let S := univ.map e
  have hs : SlaterWitness k S := by
    unfold SlaterWitness
    have hsum : ∑ v ∈ S, ((G k).degree v+1) = S.card * (2*(2*k+3)) := by
      calc _ = ∑ _v ∈ S, 2*(2*k+3) := by
              apply sum_congr rfl
              intro v hv
              obtain ⟨j,_,rfl⟩ := mem_map.mp hv
              change (G k).degree (.inl _) + 1 = _
              rw [core_degree]
              omega
           _ = _ := by simp
    rw [hsum]
    simp [S,V,M]
    nlinarith
  have hc : S.card = k+2 := by simp [S]
  have up : slater k ≤ k+2 := Nat.sInf_le (s:={n | ∃ S : Finset (V k), S.card=n ∧ SlaterWitness k S}) ⟨S,hc,hs⟩
  refine le_antisymm up ?_
  obtain ⟨T,ht,htw⟩ := Nat.sInf_mem (s:={n | ∃ S : Finset (V k), S.card=n ∧ SlaterWitness k S}) ⟨_,S,hc,hs⟩
  have hm (v : V k) : (G k).degree v + 1 ≤ 2*(2*k+3) := by
    rcases v with i|⟨i,a⟩
    · rw [core_degree]; omega
    · rw [leaf_degree]; omega
  have bound := (show Fintype.card (V k) ≤ _ from htw).trans (sum_le_sum (s:=T) fun v _ => hm v)
  simp [V,M] at bound
  change T.card=slater k at ht
  rw [← ht]
  by_contra! h
  have := Nat.mul_le_mul_right (2*(2*k+3)) (show T.card ≤ k+1 by omega)
  nlinarith

theorem gap (k : ℕ) : (G k).Connected ∧ Chordal (G k) ∧ ClawFree (G k) ∧
    radius k = 2 ∧ slater k = k+2 :=
  ⟨connected k,chordal k,clawfree k,radius_exact k,slater_exact k⟩

theorem normalized_272_false : ¬ slater 1 ≤ radius 1 := by rw [slater_exact,radius_exact]; decide

#print axioms gap
#print axioms normalized_272_false
end SlaterPetals
