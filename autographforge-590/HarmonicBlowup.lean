import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! Clique blow-up amplification for the saturation-minus-harmonic gap.
The matching definitions and finite maximal extension are shared with the proof
of normalized 590; reproduced here to allow standalone replay. -/
namespace HarmonicBlowup
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V]
abbrev Family (V : Type*) := Finset (Finset V)
def Matching (M : Family V) : Prop := ∀ p∈M, ∀ q∈M, p≠q → Disjoint p q
def Hits (F E : Family V) : Prop := ∀ e∈E, ∃ p∈F, ¬Disjoint e p
/-- A matching is inclusion-maximal iff no edge can be added disjointly. -/
def MaxMatching (E M : Family V) : Prop := M⊆E ∧ Matching M ∧ Hits M E

private theorem extend (E B : Family V) (hne : ∀ e∈E, e.Nonempty) (hB : B⊆E) (hm : Matching B) :
    ∃ M : Family V, B⊆M ∧ MaxMatching E M := by
  classical
  let L := E.powerset.filter fun M => B⊆M ∧ Matching M
  have hb : B∈L := mem_filter.mpr ⟨mem_powerset.mpr hB,Subset.rfl,hm⟩
  obtain ⟨M,hM,hmax⟩ := exists_max_image L Finset.card ⟨B,hb⟩
  obtain ⟨hME,hBM,hmatch⟩ := mem_filter.mp hM
  have hsub := mem_powerset.mp hME
  refine ⟨M,hBM,hsub,hmatch,?_⟩
  intro e he
  by_contra! h
  have hn : e∉M := by
    intro heM
    obtain ⟨x,hx⟩ := hne _ he
    exact Finset.disjoint_left.mp (h e heM) hx hx
  have him : Matching (insert e M) := by
    intro p hp q hq hne
    by_cases hpe : p=e
    · subst p
      have hqM := (mem_insert.mp hq).resolve_left (Ne.symm hne)
      exact h _ hqM
    · have hpM := (mem_insert.mp hp).resolve_left hpe
      by_cases hqe : q=e
      · subst q; exact (h _ hpM).symm
      · exact hmatch _ hpM _ ((mem_insert.mp hq).resolve_left hqe) hne
  have hcard := hmax (insert e M) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he hsub),
    hBM.trans (subset_insert _ _),him⟩)
  rw [card_insert_of_notMem hn] at hcard
  omega


variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
def edges : Family V := G.edgeFinset.image Sym2.toFinset
private theorem edge_iff (e : Finset V) : e∈edges G ↔ ∃ x y, G.Adj x y ∧ e={x,y} := by
  constructor
  · intro he; obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    induction p using Sym2.inductionOn with
    | _ x y => exact ⟨x,y,G.mem_edgeFinset.mp hp,Sym2.toFinset_mk_eq⟩
  · rintro ⟨x,y,ha,rfl⟩
    exact mem_image.mpr ⟨s(x,y),G.mem_edgeFinset.mpr ha,Sym2.toFinset_mk_eq⟩
private theorem pair_card {e : Finset V} (he : e∈edges G) : e.card=2 := by
  obtain ⟨x,y,h,rfl⟩ := (edge_iff G _).mp he
  simp [h.ne]

noncomputable def saturation := sInf {n | ∃ M : Family V, MaxMatching (edges G) M ∧ M.card=n}
/-- Summing over ordered adjacent pairs with half the undirected weight. -/
def harmonic := ∑ x : V, ∑ y : V, if G.Adj x y then 1/((G.degree x : ℚ)+G.degree y) else 0

/-- If every independent set has size at most b, a maximal matching
leaves at most b uncovered vertices. -/
theorem match_cover (b : ℕ) (h : ∀ S : Finset V, (∀ x∈S, ∀ y∈S, ¬ G.Adj x y) → S.card≤b) :
    Fintype.card V ≤ 2*saturation G+b := by
  classical
  have hn (e : Finset V) (he : e∈edges G) : e.Nonempty := card_pos.mp (by rw [pair_card G he]; decide)
  obtain ⟨M,_,hm⟩ := extend (edges G) ∅ hn (empty_subset _) (by simp [Matching])
  obtain ⟨N,hN,hw⟩ := Nat.sInf_mem (s:={n | ∃ M : Family V, MaxMatching (edges G) M ∧ M.card=n})
    ⟨_,M,hm,rfl⟩
  let used := N.biUnion id
  let free := univ \ used
  have hu : used.card = 2*N.card := by
    have d : (N : Set (Finset V)).PairwiseDisjoint id := fun _ ha _ hb hab => hN.2.1 _ ha _ hb hab
    rw [show used.card = ∑ e∈N, e.card from card_biUnion d]
    rw [sum_congr rfl fun e he => pair_card G (hN.1 he)]
    simp [Nat.mul_comm]
  have noedge (x : V) (hx : x∈free) (y : V) (hy : y∈free) (he : G.Adj x y) : False := by
    have hmxy : {x,y}∈edges G := (edge_iff G _).mpr ⟨x,y,he,rfl⟩
    obtain ⟨p,hp,ht⟩ := hN.2.2 _ hmxy
    obtain ⟨v,hv,hp'⟩ := not_disjoint_iff.mp ht
    have hused : v∈used := mem_biUnion.mpr ⟨p,hp,hp'⟩
    rcases (by simpa using hv : v=x ∨ v=y) with rfl|rfl
    · exact (mem_sdiff.mp hx).2 hused
    · exact (mem_sdiff.mp hy).2 hused
  have hf := h free noedge
  change N.card = saturation G at hw
  have eq := card_sdiff_add_card_eq_card (subset_univ used)
  change free.card+used.card = univ.card at eq
  rw [card_univ] at eq
  omega

/-- Per ordered edge, the deficit between the vertex-normalized weights
and the harmonic weight. -/
def loss (x y : V) : ℚ := if G.Adj x y then
    (1/(G.degree x : ℚ)+1/(G.degree y : ℚ))/4 - 1/((G.degree x : ℚ)+G.degree y) else 0
omit [DecidableEq V] in
theorem loss_formula {x y : V} (h : G.Adj x y) :
    loss G x y = ((G.degree y : ℚ)-G.degree x)^2 /
      (4*(G.degree x : ℚ)*G.degree y*(G.degree x+G.degree y)) := by
  have h₁ : 0 < (G.degree x : ℚ) := by exact_mod_cast h.degree_pos_left
  have h₂ : 0 < (G.degree y : ℚ) := by exact_mod_cast h.symm.degree_pos_left
  rw [loss,if_pos h]
  field_simp
  ring
omit [DecidableEq V] in
theorem loss_nonneg (x y : V) : 0 ≤ loss G x y := by
  by_cases h : G.Adj x y
  · rw [loss_formula G h]; exact div_nonneg (sq_nonneg _) (by positivity)
  · simp [loss,h]

omit [DecidableEq V] in
private theorem normalized_row (x : V) :
    (∑ y : V, if G.Adj x y then 1/(G.degree x : ℚ) else 0) ≤ 1 := by
  classical
  have he : univ.filter (fun y => G.Adj x y) = G.neighborFinset x := by ext; simp [mem_neighborFinset]
  rw [← sum_filter,sum_const,he,nsmul_eq_mul]
  change (G.degree x : ℚ)*(1/(G.degree x : ℚ)) ≤ 1
  by_cases hx : G.degree x=0
  · simp [hx]
  · have hh : (G.degree x : ℚ)≠0 := by exact_mod_cast hx
    simp [hh]
omit [DecidableEq V] in
theorem defect_bound : ∑ x : V, ∑ y : V, loss G x y ≤ Fintype.card V/2-harmonic G := by
  let W (x y : V) : ℚ := if G.Adj x y then 1/(G.degree x : ℚ) else 0
  have b : (∑ x : V, ∑ y : V, W x y) ≤ Fintype.card V := by
    calc _ ≤ ∑ _x : V, (1:ℚ) := sum_le_sum fun x _ => normalized_row G x
         _ = _ := by simp
  have h : (∑ x : V, ∑ y : V, loss G x y)+harmonic G =
      ((∑ x : V, ∑ y : V, W x y)+(∑ x : V, ∑ y : V, W y x))/4 := by
    rw [harmonic]
    simp_rw [← sum_add_distrib]
    conv_rhs => simp only [div_eq_mul_inv,sum_mul]
    apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro y _
    by_cases h : G.Adj x y
    · simp [loss,W,h,h.symm,div_eq_mul_inv]
    · have h' : ¬G.Adj y x := fun hy => h hy.symm
      simp [loss,W,h,h']
  rw [sum_comm (f:=fun x y => W y x)] at h
  linarith
abbrev copies (m : ℕ) := Fin (m+1)
def blow (m : ℕ) : SimpleGraph (V × copies m) where
  Adj x y := G.Adj x.1 y.1 ∨ (x.1=y.1 ∧ x.2≠y.2)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.1.symm,Ne.symm h.2⟩)⟩
  loopless := ⟨fun _ => by simp⟩
instance {m : ℕ} : DecidableRel (blow G m).Adj := fun x y =>
  inferInstanceAs (Decidable (G.Adj x.1 y.1 ∨ (x.1=y.1 ∧ x.2≠y.2)))

theorem blow_degree (m : ℕ) (x : V × copies m) :
    (blow G m).degree x = G.degree x.1*(m+1)+m := by
  let A := G.neighborFinset x.1 ×ˢ (univ : Finset (copies m))
  let B := {x.1} ×ˢ (univ.erase x.2)
  have he : (blow G m).neighborFinset x = A ∪ B := by
    ext ⟨i,j⟩; rw [mem_neighborFinset]
    simp [A,B,blow,mem_neighborFinset,eq_comm]; grind
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ ha hb
    have hh := (mem_product.mp ha).1
    rw [mem_singleton.mp (mem_product.mp hb).1] at hh
    exact G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp hh)
  change ((blow G m).neighborFinset x).card=_
  rw [he,card_union_of_disjoint hd]; dsimp only [A,B]
  simp [copies]

theorem blow_matching (m : ℕ) :
    Fintype.card V*(m+1) ≤ 2*saturation (blow G m)+Fintype.card V := by
  have eq : Fintype.card V*(m+1) = Fintype.card (V × copies m) := by simp [copies]
  rw [eq]
  apply match_cover
  intro S hs
  have inj : Function.Injective (fun x : S => x.val.1) := by
    intro x y he
    apply Subtype.ext; apply Prod.ext he
    by_contra hn
    exact hs x x.2 y y.2 (Or.inr ⟨he,hn⟩)
  simpa using Fintype.card_le_of_injective _ inj
/-- Uniform arithmetic lower bound for one ordered edge of an irregular
edge block. Its two positive endpoint degrees are at most q*n and differ by q. -/
private theorem local_lower (q n A B : ℚ) (hq : 0<q) (hn : 0<n)
    (ha : 0<A) (hb : 0<B) (hau : A≤q*n) (hbu : B≤q*n) (hd : q≤B-A) :
    1/(8*q*n^3) ≤ (B-A)^2/(4*A*B*(A+B)) := by
  have hn₁ : 0 < 8*q*n^3 := by positivity
  have hn₂ : 0 < 4*A*B*(A+B) := by positivity
  apply (div_le_div_iff₀ hn₁ hn₂).mpr
  have hh : 4*A*B*(A+B) ≤ 4*(q*n)*(q*n)*(q*n+q*n) := by
    gcongr
  have hh' : q^2 ≤ (B-A)^2 := by gcongr
  calc 1*(4*A*B*(A+B)) ≤ 4*(q*n)*(q*n)*(q*n+q*n) := by simpa using hh
       _ = q^2*(8*q*n^3) := by ring
       _ ≤ (B-A)^2*(8*q*n^3) := by gcongr

theorem fiber_loss (m : ℕ) {a b : V} (hab : G.Adj a b) (hd : G.degree a < G.degree b)
    (i j : copies m) :
    1/(8*((m:ℚ)+1)*(Fintype.card V : ℚ)^3) ≤ loss (blow G m) (a,i) (b,j) := by
  have adj : (blow G m).Adj (a,i) (b,j) := Or.inl hab
  rw [loss_formula _ adj]
  let H := blow G m
  have Hn : 0<Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
  have hu (x : V × copies m) :
      ((H.degree x : ℕ) : ℚ) ≤ ((m:ℚ)+1)*Fintype.card V := by
    have := H.degree_lt_card_verts x
    simp only [Fintype.card_prod,Fintype.card_fin] at this
    exact_mod_cast (show H.degree x ≤ (m+1)*Fintype.card V from by rw [Nat.mul_comm]; omega)
  apply local_lower _ _ _ _ (by positivity) (by exact_mod_cast Hn)
    (by exact_mod_cast adj.degree_pos_left) (by exact_mod_cast adj.symm.degree_pos_left)
    (hu _) (hu _)
  dsimp only [H]
  simp only [blow_degree,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  have h : (G.degree a : ℚ)+1 ≤ G.degree b := by exact_mod_cast hd
  have hh := mul_le_mul_of_nonneg_right h (show (0:ℚ)≤m+1 by positivity)
  linarith

set_option maxHeartbeats 900000 in
theorem block_sum (m : ℕ) {a b : V} (hab : G.Adj a b) (hd : G.degree a < G.degree b) :
    ((m:ℚ)+1)/(8*(Fintype.card V : ℚ)^3) ≤
      ∑ x : V × copies m, ∑ y : V × copies m, loss (blow G m) x y := by
  let H := blow G m
  let s : ℚ := 1/(8*((m:ℚ)+1)*(Fintype.card V : ℚ)^3)
  have pick (i : copies m) : ∑ _j : copies m, s ≤ ∑ y : V × copies m, loss H (a,i) y := by
    rw [Fintype.sum_prod_type (fun y : V × copies m => loss H (a,i) y)]
    calc _ ≤ ∑ j : copies m, loss H (a,i) (b,j) := sum_le_sum fun j _ => fiber_loss G m hab hd i j
         _ ≤ _ := single_le_sum (f:=fun x : V => ∑ y : copies m, loss H (a,i) (x,y)) (fun x _ => sum_nonneg fun y _ => loss_nonneg _ _ _) (mem_univ b)
  rw [Fintype.sum_prod_type (fun x : V × copies m => ∑ y : V × copies m, loss H x y)]
  calc _ = ∑ _i : copies m, ∑ _j : copies m, s := by
            simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,s,Nat.cast_add,Nat.cast_one]
            have hq : (m:ℚ)+1≠0 := by positivity
            have hn : (Fintype.card V : ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨a⟩))
            field_simp
         _ ≤ ∑ i : copies m, ∑ y : V × copies m, loss H (a,i) y := sum_le_sum fun i _ => pick i
         _ ≤ _ := single_le_sum (f:=fun x : V => ∑ i : copies m, ∑ y : V × copies m, loss H (x,i) y)
           (fun x _ => sum_nonneg fun i _ => sum_nonneg fun y _ => loss_nonneg _ _ _) (mem_univ a)
theorem amplifier (m : ℕ) {a b : V} (hab : G.Adj a b) (hd : G.degree a < G.degree b) :
    ((m:ℚ)+1)/(8*(Fintype.card V : ℚ)^3)-(Fintype.card V : ℚ)/2 ≤
      (saturation (blow G m) : ℚ)-harmonic (blow G m) := by
  have hh := (block_sum G m hab hd).trans (defect_bound (blow G m))
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hh
  have mm : (Fintype.card V : ℚ)*((m:ℚ)+1) ≤ 2*(saturation (blow G m) : ℚ)+Fintype.card V := by
    exact_mod_cast blow_matching G m
  linarith

omit [DecidableEq V] in
theorem irregular_edge (hc : G.Connected) (hir : ¬∃ d, G.IsRegularOfDegree d) :
    ∃ a b, G.Adj a b ∧ G.degree a < G.degree b := by
  by_contra! h
  have edgeEq {a b : V} (e : G.Adj a b) : G.degree a=G.degree b :=
    le_antisymm (h b a e.symm) (h a b e)
  have pathEq {a b : V} (w : G.Walk a b) : G.degree a=G.degree b := by
    induction w with
    | nil => rfl
    | cons e _ ih => exact (edgeEq e).trans ih
  obtain ⟨v⟩ := hc.nonempty
  apply hir
  refine ⟨G.degree v,?_⟩
  intro u
  obtain ⟨p⟩ := hc.preconnected u v
  exact pathEq p

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
theorem blow_connected (m : ℕ) (hc : G.Connected) : (blow G m).Connected := by
  let f : G →g blow G m := ⟨fun x => (x,0), fun h => Or.inl h⟩
  have near (x : V × copies m) : (blow G m).Reachable x (f x.1) := by
    by_cases he : x.2=0
    · have eq : x=f x.1 := Prod.ext rfl he
      rw [←eq]
    · exact SimpleGraph.Adj.reachable (Or.inr ⟨rfl,he⟩ : (blow G m).Adj x (f x.1))
  have : Nonempty V := hc.nonempty
  constructor; intro x y
  obtain ⟨p⟩ := hc.preconnected x.1 y.1
  exact (near x).trans ((p.map f).reachable.trans (near y).symm)

/-- In particular, *every* finite connected nonregular graph gives a
connected family with arbitrarily large additive violation. -/
theorem every_irregular_base (hc : G.Connected) (hir : ¬∃ d, G.IsRegularOfDegree d) (k : ℕ) :
    ∃ m, (blow G m).Connected ∧ harmonic (blow G m)+(k:ℚ)<saturation (blow G m) := by
  obtain ⟨a,b,hab,hd⟩ := irregular_edge G hc hir
  let n := Fintype.card V
  let m := 8*n^3*(k+n+1)
  have h := amplifier G m hab hd
  refine ⟨m,blow_connected G m hc,?_⟩
  have hn : (0:ℚ)<n := by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨a⟩)
  have hden : 0<8*(n:ℚ)^3 := by positivity
  have hb : (k : ℚ)+n/2 < ((m:ℚ)+1)/(8*(n:ℚ)^3) := by
    apply (lt_div_iff₀ hden).mpr
    simp only [m,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    nlinarith [mul_pos (pow_pos hn 3) hn,pow_pos hn 3]
  change ((m:ℚ)+1)/(8*(n:ℚ)^3)-(n:ℚ)/2 ≤ _ at h
  linarith

#print axioms defect_bound
#print axioms amplifier
#print axioms every_irregular_base
end HarmonicBlowup
