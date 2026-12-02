import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat

/-! A chain of triangles joined at single vertices. Even coordinates
form the spine and odd coordinates are the triangle apices. -/
namespace TriangleChain
open Finset SimpleGraph

abbrev V (k : ℕ) := Fin (2*k+1)
def Rel {k : ℕ} (a b : V k) : Prop :=
  a.val+1=b.val ∨ b.val+1=a.val ∨
    (a.val%2=0 ∧ b.val%2=0 ∧ (a.val+2=b.val ∨ b.val+2=a.val))

def G (k : ℕ) : SimpleGraph (V k) where
  Adj := Rel
  symm := ⟨by intro a b h; unfold Rel at *; omega⟩
  loopless := ⟨by intro a h; simp [Rel] at h⟩
instance {k : ℕ} : DecidableRel (G k).Adj := fun a b => by
  change Decidable (Rel a b)
  unfold Rel
  infer_instance

def spine (k i : ℕ) (h : i ≤ k) : V k := ⟨2*i,by omega⟩

@[simp] theorem spine_val (k i : ℕ) (h : i≤k) : (spine k i h).val=2*i := rfl

private theorem next_spine {k i : ℕ} (h : i+1≤k) :
    (G k).Adj (spine k i (by omega)) (spine k (i+1) h) := by
  change Rel _ _
  unfold Rel
  simp only [spine_val]
  omega

private theorem spine_walk {k i j : ℕ} (hi : i≤k) (hj : j≤k) (hij : i≤j) :
    ∃ p : (G k).Walk (spine k i hi) (spine k j hj), p.length=j-i := by
  induction j with
  | zero =>
    have e : i=0 := by omega
    subst i
    exact ⟨.nil,by simp⟩
  | succ j ih =>
    by_cases h : i=j+1
    · subst i
      exact ⟨.nil,by simp⟩
    · obtain ⟨p,hp⟩ := ih (by omega) (by omega)
      refine ⟨p.concat (next_spine hj),?_⟩
      simp only [Walk.length_concat,hp]
      omega

private theorem spine_dist {k i j : ℕ} (hi : i≤k) (hj : j≤k) :
    (G k).dist (spine k i hi) (spine k j hj) ≤ max (i-j) (j-i) := by
  by_cases h : i≤j
  · obtain ⟨p,hp⟩ := spine_walk hi hj h
    exact ((G k).dist_le p).trans (hp.symm ▸ le_max_right _ _)
  · obtain ⟨p,hp⟩ := spine_walk hj hi (by omega)
    rw [SimpleGraph.dist_comm]
    exact ((G k).dist_le p).trans (hp.symm ▸ le_max_left _ _)

private theorem from_zero (k : ℕ) (a : V k) :
    (G k).Reachable (spine k 0 (Nat.zero_le k)) a := by
  have ha : a.val/2≤k := by omega
  obtain ⟨p,_⟩ := spine_walk (Nat.zero_le k) ha (Nat.zero_le _)
  by_cases e : a.val%2=0
  · have eq : spine k (a.val/2) ha = a := Fin.ext (by simp only [spine_val]; omega)
    exact eq ▸ p.reachable
  · have E : (G k).Adj (spine k (a.val/2) ha) a := by
      change Rel _ _
      unfold Rel
      simp only [spine_val]
      omega
    exact p.reachable.trans E.reachable

theorem connected (k : ℕ) : (G k).Connected :=
  SimpleGraph.Connected.mk fun a b => (from_zero k a).symm.trans (from_zero k b)

private theorem edge_step {k : ℕ} {a b : V k} (h : (G k).Adj a b) :
    a.val/2 ≤ b.val/2+1 ∧ b.val/2 ≤ a.val/2+1 := by
  change Rel a b at h
  unfold Rel at h
  omega

private theorem walk_step {k : ℕ} {a b : V k} (p : (G k).Walk a b) :
    a.val/2 ≤ b.val/2+p.length ∧ b.val/2 ≤ a.val/2+p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have e := edge_step h
    simp only [Walk.length_cons]
    omega

private theorem dist_step {k : ℕ} (a b : V k) :
    a.val/2 ≤ b.val/2+(G k).dist a b ∧ b.val/2 ≤ a.val/2+(G k).dist a b := by
  obtain ⟨p,hp⟩ := (connected k).exists_walk_length_eq_dist a b
  rw [← hp]
  exact walk_step p

private theorem least_to_spine {k : ℕ} (m : ℕ) (hm : m≤k)
    (a : V k) (h : m≤(k+1)/2 ∧ k-m≤(k+1)/2) :
    (G k).dist (spine k m hm) a ≤ (k+1)/2 := by
  have ha : a.val/2≤k := by omega
  by_cases he : a.val%2=0
  · have eq : spine k (a.val/2) ha = a := Fin.ext (by simp only [spine_val]; omega)
    rw [← eq]
    have b := spine_dist hm ha
    omega
  · by_cases hb : a.val/2<m
    · have hax : a.val/2+1≤k := by omega
      let x : V k := spine k (a.val/2+1) hax
      have E : (G k).Adj x a := by
        change Rel x a
        unfold Rel x
        simp only [spine_val]
        omega
      have D := (connected k).dist_triangle (u:=spine k m hm) (v:=x) (w:=a)
      have hd := spine_dist hm hax
      have ee : (G k).dist x a=1 := SimpleGraph.dist_eq_one_iff_adj.mpr E
      rw [ee] at D
      dsimp only [x] at D
      omega
    · let x : V k := spine k (a.val/2) ha
      have E : (G k).Adj x a := by
        change Rel x a
        unfold Rel x
        simp only [spine_val]
        omega
      have D := (connected k).dist_triangle (u:=spine k m hm) (v:=x) (w:=a)
      have hd := spine_dist hm ha
      have ee : (G k).dist x a=1 := SimpleGraph.dist_eq_one_iff_adj.mpr E
      rw [ee] at D
      dsimp only [x] at D
      have : a.val/2<k := by omega
      omega

def HasRadius (k r : ℕ) : Prop := ∃ a : V k, ∀ b, (G k).dist a b ≤ r
noncomputable def radius (k : ℕ) := sInf {r | HasRadius k r}

theorem radius_exact (k : ℕ) : radius k=(k+1)/2 := by
  have le : k/2≤k := by omega
  have witness : HasRadius k ((k+1)/2) := ⟨spine k (k/2) le,
    fun a => least_to_spine (k/2) le a (by omega)⟩
  apply le_antisymm (Nat.sInf_le witness)
  obtain ⟨a,ha⟩ : HasRadius k (radius k) :=
    Nat.sInf_mem (s := {r | HasRadius k r}) ⟨_,witness⟩
  have h0 := dist_step a (spine k 0 (Nat.zero_le k))
  have hk := dist_step a (spine k k le_rfl)
  have e0 := ha (spine k 0 (Nat.zero_le k))
  have ek := ha (spine k k le_rfl)
  simp only [spine_val] at h0 hk
  change (k+1)/2 ≤ radius k
  omega

/-- Natural coordinate order is a perfect elimination order. -/
theorem later_neighbors {k : ℕ} {a b c : V k}
    (hb : a.val<b.val) (hc : a.val<c.val) (hne : b≠c)
    (e : (G k).Adj a b) (f : (G k).Adj a c) : (G k).Adj b c := by
  have hh : b.val≠c.val := fun H => hne (Fin.ext H)
  change Rel _ _ at e f ⊢
  unfold Rel at *
  omega


private def coordNeighbors {k : ℕ} (a : V k) : Finset ℕ :=
  if a.val=0 then {1,2}
  else if a.val=2*k then {a.val-1,a.val-2}
  else if a.val%2=0 then {a.val-2,a.val-1,a.val+1,a.val+2}
  else {a.val-1,a.val+1}

private theorem neighborCoords {k : ℕ} (hk : 0<k) (a : V k) :
    ((G k).neighborFinset a).image Fin.val = coordNeighbors a := by
  ext x
  have E : x ∈ ((G k).neighborFinset a).image Fin.val ↔ x < 2*k+1 ∧
      (a.val+1=x ∨ x+1=a.val ∨
      (a.val%2=0 ∧ x%2=0 ∧ (a.val+2=x ∨ x+2=a.val))) := by
    constructor
    · intro h
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      exact ⟨b.isLt,((G k).mem_neighborFinset a b).mp hb⟩
    · intro ⟨h,hx⟩
      exact mem_image.mpr ⟨⟨x,h⟩,((G k).mem_neighborFinset a ⟨x,h⟩).mpr hx,rfl⟩
  rw [E]
  unfold coordNeighbors
  split_ifs with h1 h2 h3 <;> simp only [mem_insert,mem_singleton] <;> omega

theorem degree_exact {k : ℕ} (hk : 0<k) (a : V k) :
    (G k).degree a = if 0<a.val ∧ a.val<2*k ∧ a.val%2=0 then 4 else 2 := by
  rw [← card_neighborFinset_eq_degree, ← card_image_of_injective _ Fin.val_injective,neighborCoords hk]
  unfold coordNeighbors
  by_cases h0 : a.val=0
  · have hh : ¬(0<a.val ∧ a.val<2*k ∧ a.val%2=0) := by omega
    rw [if_pos h0,if_neg hh]
    decide
  · by_cases hf : a.val=2*k
    · have hnot : ¬(0<a.val ∧ a.val<2*k ∧ a.val%2=0) := by omega
      have hne : a.val-1 ≠ a.val-2 := by omega
      rw [if_neg h0,if_pos hf,if_neg hnot,card_insert_of_notMem (by simpa using hne),card_singleton]
    · by_cases he : a.val%2=0
      · have hb : 0<a.val ∧ a.val<2*k ∧ a.val%2=0 := by omega
        
        have h₃ : a.val-1 ∉ ({a.val+1,a.val+2}:Finset ℕ) := by simp; omega
        have h₄ : a.val-2 ∉ ({a.val-1,a.val+1,a.val+2}:Finset ℕ) := by
          simp only [mem_insert,mem_singleton]
          omega
        rw [if_neg h0,if_neg hf,if_pos he,if_pos hb,card_insert_of_notMem h₄,
          card_insert_of_notMem h₃,card_insert_of_notMem (by simp),card_singleton]
      · have hnot : ¬(0<a.val ∧ a.val<2*k ∧ a.val%2=0) := by omega
        rw [if_neg h0,if_neg hf,if_neg he,if_neg hnot,card_insert_of_notMem (by simp),card_singleton]

theorem even_degree {k : ℕ} (hk : 0<k) (a : V k) : Even ((G k).degree a) := by
  rw [degree_exact hk]
  split <;> decide

def SlaterWitness {k : ℕ} (S : Finset (V k)) : Prop :=
  2*k+1 ≤ ∑ v∈S, ((G k).degree v+1)

noncomputable def slaterNumber (k : ℕ) := sInf {n | ∃ S : Finset (V k), S.card=n ∧ SlaterWitness S}

theorem slater_exact {k : ℕ} (hk : 2≤k) : slaterNumber k=(2*k+5)/5 := by
  classical
  let s := (2*k+5)/5
  have hs : s<k := by dsimp [s]; omega
  let f (i : Fin s) : V k := spine k (i.val+1) (by omega)
  have hinj : Function.Injective f := by
    intro i j e
    apply Fin.ext
    have e' := congrArg Fin.val e
    change 2*(i.val+1)=2*(j.val+1) at e'
    omega
  let S := (univ : Finset (Fin s)).image f
  have hS : S.card=s := by rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin]
  have dag (v : V k) (hv : v ∈ S) : (G k).degree v=4 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    rw [degree_exact (by omega),if_pos ?_]
    change 0<2*(i.val+1) ∧ 2*(i.val+1)<2*k ∧ (2*(i.val+1))%2=0
    omega
  have H : SlaterWitness S := by
    unfold SlaterWitness
    calc
      2*k+1 ≤ 5*s := by dsimp [s]; omega
      _ = ∑ _v ∈ S, 5 := by simp [hS,Nat.mul_comm]
      _ = ∑ v ∈ S, ((G k).degree v+1) :=
        sum_congr rfl fun v hv => by rw [dag v hv]
  have he : s ∈ {n | ∃ S : Finset (V k), S.card=n ∧ SlaterWitness S} := ⟨S,hS,H⟩
  apply le_antisymm (Nat.sInf_le he)
  obtain ⟨T,hT,hW⟩ : ∃ T : Finset (V k), T.card=slaterNumber k ∧ SlaterWitness T :=
    Nat.sInf_mem (s := {n | ∃ S : Finset (V k), S.card=n ∧ SlaterWitness S}) ⟨s,he⟩
  have hh : ∑ v ∈ T, ((G k).degree v+1) ≤ 5*T.card := calc
    _ ≤ ∑ _v ∈ T, 5 := sum_le_sum fun v _ => by
      rw [degree_exact (by omega)]
      split <;> decide
    _ = _ := by simp [Nat.mul_comm]
  change 2*k+1 ≤ ∑ v∈T, ((G k).degree v+1) at hW
  change (2*k+5)/5 ≤ slaterNumber k
  omega


private theorem cycle_neighbors {n : ℕ} (i : Fin (n+4)) :
    let a := i-1
    let b := i+1
    (cycleGraph (n+4)).Adj i a ∧ (cycleGraph (n+4)).Adj i b ∧
    a ≠ b ∧ ¬(cycleGraph (n+4)).Adj a b := by
  dsimp only
  have two : ((1 : Fin (n+4))+1).val=2 := by
    change (1+1)%(n+4)=2
    exact Nat.mod_eq_of_lt (by omega)
  have th : ((1 : Fin (n+4))+1+1).val=3 := by
    rw [Fin.val_add,two]
    change (2+1)%(n+4)=3
    exact Nat.mod_eq_of_lt (by omega)
  have e0 : ((1 : Fin (n+4))+1) ≠ 0 := by
    intro e
    have := congrArg Fin.val e
    rw [two] at this
    change 2=0 at this
    omega
  have e1 : ((1 : Fin (n+4))+1) ≠ 1 := by
    intro e
    have := congrArg Fin.val e
    rw [two] at this
    change 2=1 at this
    omega
  have e3 : ((1 : Fin (n+4))+1+1) ≠ 0 := by
    intro e
    have := congrArg Fin.val e
    rw [th] at this
    change 3=0 at this
    omega
  constructor
  · rw [cycleGraph_adj]
    exact Or.inl (sub_sub_cancel i 1)
  constructor
  · rw [cycleGraph_adj]
    exact Or.inr (add_sub_cancel_left i 1)
  constructor
  · intro e
    have h : i = (i+1)+1 := (sub_eq_iff_eq_add).mp e
    rw [add_assoc] at h
    exact e0 (add_left_cancel (h.symm.trans (add_zero i).symm))
  · intro he
    rw [cycleGraph_adj] at he
    rcases he with h|h
    · have h' : i-1=(i+1)+1 := (sub_eq_iff_eq_add').mp h
      have hh : i=((i+1)+1)+1 := (sub_eq_iff_eq_add).mp h'
      simp only [add_assoc] at hh
      exact e3 (add_left_cancel (hh.symm.trans (add_zero i).symm))
    · have h' : i+1=(i-1)+1 := (sub_eq_iff_eq_add').mp h
      rw [sub_add_cancel] at h'
      exact e1 (by
        have H : (1 : Fin (n+4))=0 := add_left_cancel (h'.trans (add_zero i).symm)
        simp [H])

/-- No induced cycle of length at least four. -/
theorem chordal (k : ℕ) (n : ℕ) : IsEmpty (cycleGraph (n+4) ↪g G k) := by
  classical
  refine ⟨fun f => ?_⟩
  obtain ⟨i,_,hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (n+4)))
    (fun j => (f j).val) Finset.univ_nonempty
  have hb (j : Fin (n+4)) (ne : i≠j) : (f i).val < (f j).val := by
    have l := hmin j (mem_univ j)
    by_contra hn
    exact ne (f.injective (Fin.ext (by omega)))
  obtain ⟨e₁,e₂,d,nh⟩ := cycle_neighbors i
  have E₁ : (G k).Adj (f i) (f (i-1)) := f.map_rel_iff.mpr e₁
  have E₂ : (G k).Adj (f i) (f (i+1)) := f.map_rel_iff.mpr e₂
  exact nh (f.map_rel_iff.mp
    (later_neighbors (hb _ e₁.ne) (hb _ e₂.ne) (fun h => d (f.injective h)) E₁ E₂))

theorem normalized_501 (m : ℕ) :
    let k := 10*m+7
    (G k).Connected ∧ (∀ n, IsEmpty (cycleGraph (n+4) ↪g G k)) ∧
    (∀ a, Even ((G k).degree a)) ∧ radius k=5*m+4 ∧
    slaterNumber k=4*m+3 ∧ radius k=slaterNumber k+m+1 := by
  dsimp only
  refine ⟨connected _,chordal _,even_degree (by omega),?_,?_,?_⟩
  · rw [radius_exact]
    omega
  · rw [slater_exact (by omega)]
    omega
  · rw [radius_exact,slater_exact (by omega)]
    omega

#print axioms normalized_501
end TriangleChain
