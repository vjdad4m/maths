import Connected
import Ports

/-!
# From a longest path to a forced Hamiltonian endpoint

The finite premise EndpointTest concerns cycles with possible chords.
The bound on the circumference and the restriction on allowed lengths
are separate hypotheses. No search program runs in this proof.
-/

namespace Erdos64.Rotations
open Finset
open scoped Classical
noncomputable section
variable {V : Type} {E : V → V → Prop} {L n : ℕ} {p : ℕ → V}

/-- Only the first L entries are used, starting at index zero. -/
structure Path (E : V → V → Prop) (L : ℕ) (p : ℕ → V) : Prop where
  inj : ∀ i < L, ∀ j < L, p i = p j → i = j
  step : ∀ i, i+1 < L → E (p i) (p (i+1))

def Cycle (E : V → V → Prop) (n : ℕ) (x : Fin n → V) : Prop :=
  3 ≤ n ∧ Function.Injective x ∧ ∀ i, E (x i) (x (succC i))

def Allowed (E : V → V → Prop) : Prop :=
  ∀ m : ℕ, ∀ f : Fin m → V, Cycle E m f → ClawFree.permitted m

/-- Label n-1 is the attachment. Reverse the cyclic order to place
it at 0 as in the search. Every spanning path ending at the attachment
must have a full degree-three vertex at its other end. -/
def EndpointTest (N : ℕ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ N → ∀ A : Fin n → Fin n → Prop,
    (∀ i, ¬ A i i) → (∀ i j, A i j → A j i) →
    (∀ i, A i (succC i)) → Allowed A →
    (∀ i, degree univ A i ≤ 3) →
    (∀ i : Fin n, i.val = n-1 → degree univ A i ≤ 2) →
    (∀ f : ℕ → Fin n, Path A n f → (f (n-1)).val = n-1 →
      degree univ A (f 0) = 3) → False

def verts (p : ℕ → V) (n : ℕ) : Finset V := (range n).image p

private theorem mem_verts {x : V} :
    x ∈ verts p n ↔ ∃ i < n, p i = x := by simp [verts]

private theorem prefix_cycle (hs : ∀ x y, E x y → E y x)
    (hp : Path E L p) (h : 3 ≤ n) (le : n ≤ L) (back : E (p 0) (p (n-1))) :
    Cycle E n (fun i => p i.val) := by
  refine ⟨h,fun i j he => Fin.ext (hp.inj i (by omega) j (by omega) he),?_⟩
  intro i
  unfold succC
  split
  · exact hp.step i (by omega)
  · change E (p i.val) (p 0)
    rw [show i.val = n-1 by omega]
    exact hs _ _ back

private theorem path_bound [Fintype V] (hp : Path E L p) : L ≤ Fintype.card V := by
  let f : Fin L → V := fun i => p i.val
  have hf : Function.Injective f :=
    fun i j he => Fin.ext (hp.inj _ i.isLt _ j.isLt he)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

def Longest (E : V → V → Prop) (L : ℕ) : Prop :=
  ∀ m, ∀ q : ℕ → V, Path E m q → m ≤ L

private theorem longest_exists [Fintype V] [Nonempty V] (E : V → V → Prop) :
    ∃ L, 0 < L ∧ Longest E L ∧ ∃ q, Path E L q := by
  let T := (range (Fintype.card V + 1)).filter (fun m => ∃ q, Path E m q)
  have one : 1 ∈ T := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact mem_filter.mpr ⟨mem_range.mpr (by have := Fintype.card_pos (α := V); omega),
      fun _ => v, fun _ _ _ _ _ => by omega,fun _ _ => by omega⟩
  have h : T.Nonempty := ⟨1,one⟩
  exact ⟨_,le_max' T _ one,fun m q hq => le_max' T _
    (mem_filter.mpr ⟨mem_range.mpr (by have := path_bound hq; omega),q,hq⟩),
    (mem_filter.mp (max'_mem T h)).2⟩

private theorem confined (hs : ∀ x y, E x y → E y x) (hL : Longest E L)
    (hp : Path E L p) (hl : 0 < L) {x : V} (hx : E (p 0) x) :
    x ∈ verts p L := by
  by_contra hout
  have ne (i : ℕ) (hi : i < L) : p i ≠ x := fun he => hout (mem_verts.mpr ⟨i,hi,he⟩)
  let q : ℕ → V := fun i => if i = 0 then x else p (i-1)
  have hq : Path E (L+1) q := by
    constructor
    · intro i hi j hj he
      simp only [q] at he
      split_ifs at he with h1 h2 h2
      · omega
      · exact (ne _ (show j-1 < L by omega) he.symm).elim
      · exact (ne _ (show i-1 < L by omega) he).elim
      · have := hp.inj (i-1) (by omega) (j-1) (by omega) he
        omega
    · intro i hi
      cases i with
      | zero => exact hs _ _ hx
      | succ i => exact hp.step i (by omega)
  have := hL _ _ hq
  omega

/-- The furthest return to the start, maximized over all longest paths. -/
def MaxReturn (E : V → V → Prop) (L n : ℕ) : Prop :=
  ∀ q : ℕ → V, Path E L q → ∀ i < L, E (q 0) (q i) → i < n

private theorem max_return [Fintype V] (hs : ∀ x y, E x y → E y x)
    (hd : ∀ v, degree univ E v = 3) (hl : 0 < L)
    (hL : Longest E L) (hp : Path E L p) :
    ∃ n, 3 ≤ n ∧ n ≤ L ∧ MaxReturn E L n ∧
      ∃ q, Path E L q ∧ E (q 0) (q (n-1)) := by
  let T := (range L).filter (fun i => ∃ q, Path E L q ∧ E (q 0) (q i))
  have witness : ∃ i ∈ T, 2 ≤ i := by
    by_contra h
    have sub : (univ.filter (E (p 0))) ⊆ verts p 2 := by
      intro y hy
      have e := (mem_filter.mp hy).2
      obtain ⟨i,hi,rfl⟩ := mem_verts.mp (confined hs hL hp hl e)
      exact mem_verts.mpr ⟨i, Nat.lt_of_not_ge (fun ge =>
        h ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,p,hp,e⟩,ge⟩),rfl⟩
    have hle : degree univ E (p 0) ≤ #(range 2) := (card_le_card sub).trans card_image_le
    rw [hd,card_range] at hle
    omega
  obtain ⟨i,hi,h2⟩ := witness
  have t : T.Nonempty := ⟨i,hi⟩
  let j := T.max' t
  have hmax : i ≤ j := le_max' _ _ hi
  obtain ⟨hj,q,hq,edge⟩ := mem_filter.mp (max'_mem T t)
  have hj' : j < L := mem_range.mp hj
  refine ⟨j+1,by omega,by omega,?_,q,hq,edge⟩
  intro f hf k hk he
  exact Nat.lt_succ_of_le (le_max' T _ (mem_filter.mpr ⟨mem_range.mpr hk,f,hf,he⟩))

private theorem bounded_head (hs : ∀ x y, E x y → E y x) (hL : Longest E L)
    (hp : Path E L p) (hl : 0 < L) (hm : MaxReturn E L n)
    {v : V} (hv : E (p 0) v) : v ∈ verts p n := by
  obtain ⟨i,hi,rfl⟩ := mem_verts.mp (confined hs hL hp hl hv)
  exact mem_verts.mpr ⟨i,hm p hp i hi hv,rfl⟩

private theorem prefix_proper [Fintype V] (hs : ∀ x y, E x y → E y x)
    (hc : ConnectedOn univ E)
    (circ : ∀ m : ℕ, ∀ f : Fin m → V, Cycle E m f → 37*m < 36*Fintype.card V)
    (hL : Longest E L) (hp : Path E L p) (h : 3 ≤ L)
    (back : E (p 0) (p (L-1))) : False := by
  have size := circ L _ (prefix_cycle hs hp h (le_refl _) back)
  have le : #(verts p L) ≤ L := (card_image_le).trans (card_range L).le
  have proper : verts p L ⊂ (univ : Finset V) := by
    refine ⟨subset_univ _,fun hsub => ?_⟩
    have := card_le_card hsub
    rw [card_univ] at this
    omega
  obtain ⟨x,hx,y,hy,he⟩ := hc _ proper ⟨p 0,mem_verts.mpr ⟨0,by omega,rfl⟩⟩
  obtain ⟨k,hk,rfl⟩ := mem_verts.mp hx
  let r (i : ℕ) := if k+i < L then k+i else k+i-L
  have rb (i : ℕ) (hi : i < L) : r i < L := by unfold r; split <;> omega
  have hq : Path E L (p ∘ r) := by
    constructor
    · intro i hi j hj eq
      have er := hp.inj _ (rb i hi) _ (rb j hj) eq
      unfold r at er
      split_ifs at er <;> omega
    · intro i hi
      simp only [Function.comp_apply,r]
      split_ifs with a b b
      · exact hp.step (k+i) (by omega)
      · rw [show k+i = L-1 by omega,show k+(i+1)-L = 0 by omega]
        exact hs _ _ back
      · omega
      · rw [show k+(i+1)-L = (k+i-L)+1 by omega]
        exact hp.step _ (by omega)
  have he' : E ((p ∘ r) 0) y := by simpa [r,hk] using he
  obtain ⟨i,hi,hiy⟩ := mem_verts.mp (confined hs hL hq (by omega) he')
  exact (mem_sdiff.mp hy).2 (mem_verts.mpr ⟨r i,rb i hi,hiy⟩)

private theorem splice (hp : Path E L p) (h : 3 ≤ n) (le : n ≤ L)
    (f : ℕ → Fin n)
    (hf : Path (fun i j : Fin n => E (p i.val) (p j.val)) n f)
    (endpt : (f (n-1)).val = n-1) :
    Path E L (fun i => p (if i < n then (f i).val else i)) := by
  constructor
  · intro i hi j hj eq
    have e := hp.inj _ (by split <;> omega) _ (by split <;> omega) eq
    split_ifs at e with a b b
    · exact hf.inj _ a _ b (Fin.ext e)
    · omega
    · omega
    · exact e
  · intro i hi
    split_ifs with a b b
    · exact hf.step i b
    · rw [show (f i).val = i by rw [show i = n-1 by omega,endpt]]
      exact hp.step i hi
    · omega
    · exact hp.step i hi

private theorem relabel_degree (hp : Path E L p) (le : n ≤ L) (i : Fin n) :
    degree univ (fun j k : Fin n => E (p j.val) (p k.val)) i =
    degree (verts p n) E (p i.val) := by
  unfold degree
  refine card_bij (fun j _ => p j.val) ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨mem_verts.mpr ⟨_,j.isLt,rfl⟩,(mem_filter.mp hj).2⟩
  · intro j _ k _ e
    exact Fin.ext (hp.inj j.val (by omega) k.val (by omega) e)
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_verts.mp hx
    exact ⟨⟨j,hj⟩,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩

private theorem head_degree [Fintype V] (hs : ∀ x y, E x y → E y x)
    (hd : ∀ v, degree univ E v = 3)
    (hL : Longest E L) (hp : Path E L p) (h : 3 ≤ n) (le : n ≤ L)
    (hm : MaxReturn E L n) (f : ℕ → Fin n)
    (hf : Path (fun i j : Fin n => E (p i.val) (p j.val)) n f)
    (endpt : (f (n-1)).val = n-1) :
    degree univ (fun i j : Fin n => E (p i.val) (p j.val)) (f 0) = 3 := by
  rw [relabel_degree hp le]
  have hq := splice hp h le f hf endpt
  have eq : (verts p n).filter (E (p (f 0).val)) = univ.filter (E (p (f 0).val)) := by
    refine Subset.antisymm (filter_subset_filter _ (subset_univ _)) ?_
    intro z hz
    have edge := (mem_filter.mp hz).2
    have hzero : (0 : ℕ) < n := by omega
    have hz' := bounded_head hs hL hq (by omega) hm (v := z) (by
      simp only [if_pos hzero]
      exact edge)
    obtain ⟨i,hi,he⟩ := mem_verts.mp hz'
    rw [if_pos hi] at he
    exact mem_filter.mpr ⟨mem_verts.mpr ⟨_,(f i).isLt,he⟩,edge⟩
  unfold degree
  rw [eq]
  exact hd _

private theorem tail_degree [Fintype V] (hd : ∀ v, degree univ E v = 3)
    (hp : Path E L p) (h : 3 ≤ n) (lt : n < L)
    (i : Fin n) (hi : i.val = n-1) :
    degree univ (fun j k : Fin n => E (p j.val) (p k.val)) i ≤ 2 := by
  rw [relabel_degree hp lt.le,hi]
  have he : E (p (n-1)) (p n) := by
    simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using hp.step (n-1) (by omega)
  have ss : (verts p n).filter (E (p (n-1))) ⊂ univ.filter (E (p (n-1))) := by
    refine ⟨filter_subset_filter _ (subset_univ _),fun sub => ?_⟩
    have hv := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ (p n),he⟩))).1
    obtain ⟨j,hj,ej⟩ := mem_verts.mp hv
    have := hp.inj j (by omega) n lt ej
    omega
  have d : degree (verts p n) E (p (n-1)) < degree univ E (p (n-1)) := card_lt_card ss
  rw [hd] at d
  omega

/-- Some cycle must be longer than the endpoint test cutoff. -/
theorem long_cycle [Fintype V] [Nonempty V] {N : ℕ} (test : EndpointTest N)
    (hir : ∀ v, ¬ E v v) (hs : ∀ x y, E x y → E y x) (hc : ConnectedOn univ E)
    (hd : ∀ v, degree univ E v = 3) (ha : Allowed E)
    (circ : ∀ m : ℕ, ∀ f : Fin m → V, Cycle E m f → 37*m < 36*Fintype.card V) :
    ∃ n : ℕ, N < n ∧ ∃ x : Fin n → V, Cycle E n x := by
  obtain ⟨L,hl,hL,r,hr⟩ := longest_exists E
  obtain ⟨n,h,le,hm,p,hp,back⟩ := max_return hs hd hl hL hr
  have hcyc := prefix_cycle hs hp h le back
  have lt : n < L := by
    rcases le.eq_or_lt with rfl | lt
    · exact (prefix_proper hs hc circ hL hp h back).elim
    · exact lt
  refine ⟨n,?_,_,hcyc⟩
  by_contra! hsmall
  let A (i j : Fin n) := E (p i.val) (p j.val)
  apply test n h hsmall A (fun i => hir _) (fun i j => hs _ _) hcyc.2.2
  · intro m f hcycle
    refine ha m (fun i => p (f i).val) ⟨hcycle.1,?_,hcycle.2.2⟩
    intro i j e
    exact hcycle.2.1 (hcyc.2.1 e)
  · intro i
    dsimp only [A]
    rw [relabel_degree hp le]
    exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hd _).le
  · exact tail_degree hd hp h lt
  · exact head_degree hs hd hL hp h le hm

#print axioms long_cycle

/-- The order bound in the contracted graph. Both remaining inputs
are explicit. The first is finite. The second is the count in Ears.md. -/
theorem contracted_744 [Fintype V] [Nonempty V] (test : EndpointTest 512)
    (hir : ∀ v, ¬ E v v) (hs : ∀ x y, E x y → E y x) (hc : ConnectedOn univ E)
    (hd : ∀ v, degree univ E v = 3) (ha : Allowed E)
    (ears : ∀ m : ℕ, ∀ f : Fin m → V, Cycle E m f → ClawFree.EarCount m (Fintype.card V)) :
    744 ≤ Fintype.card V := by
  obtain ⟨n,hn,x,hx⟩ := long_cycle test hir hs hc hd ha (by
    intro m f h
    have := ClawFree.ear_circumference (ears m f h)
    omega)
  exact ClawFree.ear_cutoff (ears n x hx) hn

#print axioms contracted_744

/-- No shorter cycle exceeds 512. -/
def FirstAbove (E : V → V → Prop) (n : ℕ) : Prop :=
  512 < n ∧ ∀ l, 512 < l → ∀ f : Fin l → V, Cycle E l f → n ≤ l

/-- The extra counting premise is needed only for a shortest cycle
above the cutoff. The existence and minimization are part of the proof. -/
theorem contracted_1150 [Fintype V] [Nonempty V] (test : EndpointTest 512)
    (hir : ∀ v, ¬ E v v) (hs : ∀ x y, E x y → E y x) (hc : ConnectedOn univ E)
    (hd : ∀ v, degree univ E v = 3) (ha : Allowed E)
    (ears : ∀ m : ℕ, ∀ f : Fin m → V, Cycle E m f → ClawFree.EarCount m (Fintype.card V))
    (ports : ∀ m : ℕ, FirstAbove E m → ∀ f : Fin m → V, Cycle E m f →
      ClawFree.FirstCount m (Fintype.card V)) :
    1150 ≤ Fintype.card V := by
  have large := long_cycle test hir hs hc hd ha (by
    intro m f h
    have := ClawFree.ear_circumference (ears m f h)
    omega)
  obtain ⟨hl,x,hx⟩ := Nat.find_spec large
  have first : FirstAbove E (Nat.find large) :=
    ⟨hl, fun _ h f hf => Nat.find_min' large ⟨h,f,hf⟩⟩
  exact ClawFree.port_bound (ports _ first x hx) (ClawFree.ear_circumference (ears _ x hx))

#print axioms contracted_1150
end
end Erdos64.Rotations
