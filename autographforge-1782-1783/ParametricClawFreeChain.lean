import ParametricDiamondArms

namespace ClawFreeChain
open Finset SimpleGraph
open CubicAttachment.BranchAssembly
set_option maxHeartbeats 12000000

private def edgeBit {n : ℕ} (es : List (ℕ × ℕ)) (a b : Fin n) : Bool :=
  es.contains (a.val,b.val) || es.contains (b.val,a.val)

private def baseGraph {n : ℕ} (es : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj a b := a≠b ∧ edgeBit es a b=true
  symm := ⟨fun _ _ h=>⟨h.1.symm,by simpa only [edgeBit,Bool.or_comm] using h.2⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

private instance {n : ℕ} (es : List (ℕ × ℕ)) : DecidableRel (baseGraph (n:=n) es).Adj :=
  fun _ _=>inferInstanceAs (Decidable (_≠_ ∧ edgeBit es _ _=true))

def diamond : SimpleGraph (Fin 4) := baseGraph [(0,1),(0,2),(1,2),(1,3),(2,3)]
def cap : SimpleGraph (Fin 7) := baseGraph
  [(0,1),(0,2),(0,3),(1,2),(1,3),(2,4),(3,5),(4,5),(4,6),(5,6)]
instance : DecidableRel diamond.Adj := inferInstanceAs (DecidableRel (baseGraph _).Adj)
instance : DecidableRel cap.Adj := inferInstanceAs (DecidableRel (baseGraph _).Adj)

theorem diamond_degree : ∀ v : Fin 4,diamond.degree v=if v=0 ∨ v=3 then 2 else 3 := by decide +kernel
theorem cap_degree : ∀ v : Fin 7,cap.degree v=if v=6 then 2 else 3 := by decide +kernel

private theorem connected_of_down {n : ℕ} (G : SimpleGraph (Fin (n+1)))
    (step : ∀ v : Fin (n+1),v≠0 → ∃ u,u<v ∧ G.Adj v u) : G.Connected := by
  have R (i : ℕ) : ∀ v : Fin (n+1),v.val=i → G.Reachable 0 v := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro v e
      by_cases is0 : v=0
      · subst v; exact .rfl
      · obtain ⟨u,lt,ed⟩ := step v is0
        have lt' : u.val < i := e ▸ lt
        exact (ih _ lt' u rfl).trans ed.symm.reachable
  exact ⟨fun x y=>(R _ x rfl).symm.trans (R _ y rfl)⟩

theorem diamond_conn : diamond.Connected := connected_of_down diamond (by decide +kernel)
theorem cap_conn : cap.Connected := connected_of_down cap (by decide +kernel)

def Arm : ℕ → Type | 0=>Fin 7 | m+1=>Fin 4⊕Arm m
instance armFinite : (m : ℕ) → Fintype (Arm m)
  | 0=>inferInstanceAs (Fintype (Fin 7))
  | m+1=>letI := armFinite m; inferInstanceAs (Fintype (Fin 4⊕Arm m))
instance armEq : (m : ℕ) → DecidableEq (Arm m)
  | 0=>inferInstanceAs (DecidableEq (Fin 7))
  | m+1=>letI := armEq m; inferInstanceAs (DecidableEq (Fin 4⊕Arm m))

def port : (m : ℕ) → Arm m | 0=>(6:Fin 7) | _+1=>Sum.inl (0:Fin 4)

def arm : (m : ℕ) → SimpleGraph (Arm m)
  | 0=>cap
  | m+1=>join diamond (arm m) 3 (port m)
instance armDec : (m : ℕ) → DecidableRel (arm m).Adj
  | 0=>inferInstanceAs (DecidableRel cap.Adj)
  | m+1=>letI := armDec m; inferInstanceAs (DecidableRel (join diamond (arm m) 3 (port m)).Adj)

def Whole (m : ℕ) := Fin 7⊕Arm m
instance (m : ℕ) : Fintype (Whole m) := inferInstanceAs (Fintype (Fin 7⊕Arm m))
instance (m : ℕ) : DecidableEq (Whole m) := inferInstanceAs (DecidableEq (Fin 7⊕Arm m))
def chain (m : ℕ) : SimpleGraph (Whole m) := join cap (arm m) 6 (port m)
instance (m : ℕ) : DecidableRel (chain m).Adj :=
  inferInstanceAs (DecidableRel (join cap (arm m) 6 (port m)).Adj)

theorem arm_card (m : ℕ) : Fintype.card (Arm m)=4*m+7 := by
  induction m with
  | zero => decide
  | succ m ih =>
    change Fintype.card (Fin 4⊕Arm m)=4*(m+1)+7
    rw [Fintype.card_sum,Fintype.card_fin,ih]
    omega

theorem order (m : ℕ) : Fintype.card (Whole m)=4*m+14 := by
  change Fintype.card (Fin 7⊕Arm m)=4*m+14
  rw [Fintype.card_sum,Fintype.card_fin,arm_card]
  omega

theorem arm_conn (m : ℕ) : (arm m).Connected := by
  induction m with
  | zero => exact cap_conn
  | succ m ih => exact join_connected diamond (arm m) 3 (port m) diamond_conn ih

theorem connected (m : ℕ) : (chain m).Connected :=
  join_connected cap (arm m) 6 (port m) cap_conn (arm_conn m)

theorem arm_degree (m : ℕ) : ∀ x,(arm m).degree x=if x=port m then 2 else 3 := by
  induction m with
  | zero => exact cap_degree
  | succ m ih =>
    let J := join diamond (arm m) 3 (port m)
    have deg (u : Fin 4⊕Arm m) : J.degree u=(if u=Sum.inl (0:Fin 4) then 2 else 3) := by
      rw [ParametricDiamond.degree_as_sum J,Fintype.sum_sum_type]
      rcases u with x|x
      · change (∑ v : Fin 4,if diamond.Adj x v then (1:ℕ) else 0)+
          (∑ v : Arm m,if x=3 ∧ v=port m then (1:ℕ) else 0) =
          (if (Sum.inl x : Fin 4⊕Arm m)=Sum.inl 0 then 2 else 3)
        rw [←ParametricDiamond.degree_as_sum diamond,diamond_degree]
        by_cases h0 : x=0 <;> by_cases h3 : x=3 <;> simp_all
      · change (∑ v : Fin 4,if v=3 ∧ x=port m then (1:ℕ) else 0)+
          (∑ v : Arm m,if (arm m).Adj x v then (1:ℕ) else 0)=3
        rw [←ParametricDiamond.degree_as_sum (arm m),ih]
        by_cases h : x=port m <;> simp [h]
    exact deg

theorem cubic (m : ℕ) : ∀ x,(chain m).degree x=3 :=
  join_degree cap (arm m) 6 (port m) cap_degree (arm_degree m)

def TriangleEvery {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v,∃ a b,G.Adj v a ∧ G.Adj v b ∧ G.Adj a b

theorem triangle_join {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (p : V) (q : W)
    (hg : TriangleEvery G) (hh : TriangleEvery H) : TriangleEvery (join G H p q) := by
  rintro (v|v)
  · obtain ⟨a,b,x,y,z⟩ := hg v
    exact ⟨.inl a,.inl b,x,y,z⟩
  · obtain ⟨a,b,x,y,z⟩ := hh v
    exact ⟨.inr a,.inr b,x,y,z⟩

theorem arm_triangle (m : ℕ) : TriangleEvery (arm m) := by
  induction m with
  | zero => unfold TriangleEvery; decide +kernel
  | succ m ih =>
    exact triangle_join diamond (arm m) 3 (port m) (by unfold TriangleEvery; decide +kernel) ih

theorem chain_triangle (m : ℕ) : TriangleEvery (chain m) :=
  triangle_join cap (arm m) 6 (port m) (by unfold TriangleEvery; decide +kernel) (arm_triangle m)

theorem claw_free (m : ℕ) :
    ∀ v x y z : Whole m,(chain m).Adj v x → (chain m).Adj v y → (chain m).Adj v z →
    x≠y → x≠z → y≠z →
    (chain m).Adj x y ∨ (chain m).Adj x z ∨ (chain m).Adj y z := by
  intro v x y z vx vy vz xy xz yz
  let H := chain m
  obtain ⟨a,b,va,vb,ab⟩ := chain_triangle m v
  have subset : ({x,y,z}:Finset (Whole m))⊆H.neighborFinset v := by
    intro q h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact (H.mem_neighborFinset _ _).mpr vx
    · exact (H.mem_neighborFinset _ _).mpr vy
    · exact (H.mem_neighborFinset _ _).mpr vz
  have sz : ({x,y,z}:Finset (Whole m)).card=3 := by
    rw [card_insert_of_notMem (by simp [xy,xz]),card_pair yz]
  have equals := eq_of_subset_of_card_le subset (by rw [card_neighborFinset_eq_degree,cubic,sz])
  have aa := equals.symm ▸ (H.mem_neighborFinset _ _).mpr va
  have bb := equals.symm ▸ (H.mem_neighborFinset _ _).mpr vb
  simp only [mem_insert,mem_singleton] at aa bb
  rcases aa with rfl|rfl|rfl <;> rcases bb with rfl|rfl|rfl
  all_goals first
    | exact (ab.ne rfl).elim
    | exact Or.inl ab
    | exact Or.inl ab.symm
    | exact Or.inr (Or.inl ab)
    | exact Or.inr (Or.inl ab.symm)
    | exact Or.inr (Or.inr ab)
    | exact Or.inr (Or.inr ab.symm)

#print axioms claw_free
end ClawFreeChain
