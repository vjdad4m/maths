import PairHubs

/-!
# Two distinct low-degree branches

Use two copies joined by a bridge, and remove an isolated branch or
a pendant branch before making the copies when necessary.
-/
namespace Erdos64.Core
open SimpleGraph Finset
noncomputable section
universe u
variable {V : Type u} (G : SimpleGraph V) (a : V)

/-- Two copies, with a single edge between the copies of a. -/
def twin : SimpleGraph (Bool × V) where
  Adj x y := (x.1 = y.1 ∧ G.Adj x.2 y.2) ∨
    (x.1 ≠ y.1 ∧ x.2 = a ∧ y.2 = a)
  symm := by
    rintro x y (⟨e,h⟩ | ⟨e,g,h⟩)
    · exact Or.inl ⟨e.symm,h.symm⟩
    · exact Or.inr ⟨e.symm,h,g⟩
  loopless := by
    rintro x (⟨_,h⟩ | ⟨e,_⟩)
    · exact h.ne rfl
    · exact e rfl

variable {G a}

theorem cross {x y : Bool × V} (e : (twin G a).Adj x y)
    (ne : x.1 ≠ y.1) : s(x,y) = s((false,a),(true,a)) := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  obtain ⟨_,rfl,rfl⟩ := e.resolve_left (fun h => ne h.1)
  cases i <;> cases j <;> simp_all [Sym2.eq_iff]

theorem connecting (G : SimpleGraph V) (a : V) :
    (twin G a).IsBridge s((false,a),(true,a)) := by
  have hit {x y : Bool × V} (p : (twin G a).Walk x y) (ne : x.1 ≠ y.1) :
      s((false,a),(true,a)) ∈ p.edges := by
    induction p with
    | nil => exact (ne rfl).elim
    | @cons x y z e p ih =>
      rw [Walk.edges_cons,List.mem_cons]
      by_cases eq : x.1 = y.1
      · exact Or.inr (ih (fun f => ne (eq.trans f)))
      · exact Or.inl (cross e eq).symm
  exact isBridge_iff_adj_and_forall_walk_mem_edges.mpr
    ⟨Or.inr ⟨by simp,rfl,rfl⟩,fun p => hit p (by simp)⟩

def side (G : SimpleGraph V) (a : V) (i : Bool) : G →g twin G a where
  toFun x := (i,x)
  map_rel' := fun h => Or.inl ⟨rfl,h⟩

theorem single_side {i : Bool} {x y : V} (p : (twin G a).Walk (i,x) (i,y))
    (hp : s((false,a),(true,a)) ∉ p.edges) :
    ∃ q : G.Walk x y, Walk.map (side G a i) q = p := by
  generalize hn : p.length = n
  induction n generalizing x with
  | zero =>
    cases p with
    | nil => exact ⟨.nil,rfl⟩
    | cons => simp at hn
  | succ n ih =>
    cases p with
    | nil => simp at hn
    | cons e p =>
      rename_i w
      rw [Walk.edges_cons,List.mem_cons,not_or] at hp
      rw [Walk.length_cons,Nat.succ.injEq] at hn
      obtain ⟨j,w⟩ := w
      have eq : i = j := by
        by_contra ne
        exact hp.1 (cross e ne).symm
      subst j
      have ex : G.Adj x w := (e.resolve_right (fun k => k.1 rfl)).2
      obtain ⟨q,hq⟩ := ih p hp.2 hn
      exact ⟨.cons ex q,by rw [Walk.map_cons,hq]⟩

theorem twin_power (pow : Power (twin G a)) : Power G := by
  obtain ⟨k,⟨i,x⟩,p,hk,hp,hl⟩ := pow
  have hh := (isBridge_iff_adj_and_forall_cycle_not_mem.mp (connecting G a)).2 p hp
  obtain ⟨q,rfl⟩ := single_side p hh
  have inj : Function.Injective (side G a i) := fun _ _ e => congrArg Prod.snd e
  exact ⟨k,x,q,hk,(Walk.map_isCycle_iff_of_injective inj).mp hp,by simpa using hl⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem twin_floor [DecidableRel (twin G a).Adj]
    (ha : 2 ≤ G.degree a) (hi : ∀ x, x ≠ a → 3 ≤ G.degree x) (w : Bool × V) :
    3 ≤ (twin G a).degree w := by
  obtain ⟨i,x⟩ := w
  let t := (G.neighborFinset x).image (fun y => (i,y))
  have eq : #t = G.degree x := by
    exact (card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e)).trans
      (G.card_neighborFinset_eq_degree x)
  have sub : t ⊆ (twin G a).neighborFinset (i,x) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (mem_neighborFinset _ _ _).mpr (Or.inl ⟨rfl,(G.mem_neighborFinset _ _).mp hz⟩)
  rw [← card_neighborFinset_eq_degree]
  by_cases he : x = a
  · subst x
    have ne : (!i) ≠ i := by cases i <;> decide
    have off : (!i,a) ∉ t := by simp [t,ne.symm]
    have extra : (!i,a) ∈ (twin G a).neighborFinset (i,a) :=
      (mem_neighborFinset _ _ _).mpr (Or.inr ⟨ne.symm,rfl,rfl⟩)
    have := card_le_card (insert_subset extra sub)
    rw [card_insert_of_not_mem off,eq] at this
    omega
  exact (hi x he).trans (eq ▸ card_le_card sub)

variable {s : Finset V}

/-- A single exception of degree two is impossible for a projection using
less than half the vertices. -/
theorem second_branch (sm : Smaller V) (no : ¬ Power G)
    (small : 2 * #s < Fintype.card V) (ha : a ∈ s) (lo : 2 ≤ #(mediators G s a)) :
    ∃ x ∈ s, x ≠ a ∧ #(mediators G s x) ≤ 2 := by
  classical
  by_contra! bad
  let b : ↥s := ⟨a,ha⟩
  letI : Nonempty (Bool × ↥s) := ⟨(false,b)⟩
  apply no
  apply lift_power (s := s)
  apply twin_power (a := b)
  apply sm
  · rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
    exact small
  apply le_minDegree_of_forall_le_degree
  apply twin_floor
  · rw [degree_projection no]
    exact lo
  intro x hx
  rw [degree_projection no]
  exact bad x.val x.property (fun eq => hx (Subtype.ext eq))

/-- Removing one branch can only cost another branch a middle vertex
shared with the removed branch. -/
theorem keep_mediators (a x : V) (s : Finset V) :
    mediators G s x \ mediators G s a ⊆ mediators G (s.erase a) x := by
  intro v hv
  obtain ⟨hx,ha⟩ := mem_sdiff.mp hv
  obtain ⟨e,off,eq⟩ := mem_filter.mp hx
  have out : a ∉ G.neighborFinset v ∩ s := by
    intro f
    have ev := (G.mem_neighborFinset _ _).mp (mem_inter.mp f).1
    exact ha (mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ev.symm,off,eq⟩)
  exact mem_filter.mpr ⟨e,fun h => off (mem_erase.mp h).2,by
    rw [hits,inter_erase,erase_eq_of_not_mem out]; exact eq⟩

/-- Any set of at least two and less than half the vertices has two
different branches of projected degree at most two. -/
theorem two_branches_small (sm : Smaller V) (no : ¬ Power G)
    (big : 1 < #s) (small : 2 * #s < Fintype.card V) :
    ∃ a ∈ s, ∃ b ∈ s, b ≠ a ∧ #(mediators G s a) ≤ 2 ∧ #(mediators G s b) ≤ 2 := by
  have prop (t : Finset V) (ht : #t ≤ #s) : t ≠ univ := by
    rintro rfl
    rw [card_univ] at ht
    omega
  obtain ⟨a,ha,da⟩ := thin sm no (card_pos.mp (by omega : 0 < #s)) (prop s le_rfl)
  refine ⟨a,ha,?_⟩
  by_cases h2 : 2 ≤ #(mediators G s a)
  · obtain ⟨b,hb,ne,db⟩ := second_branch sm no small ha h2
    exact ⟨b,hb,ne,da,db⟩
  by_contra! bad
  have lost (x : V) (hx : x ∈ s.erase a) (dx : #(mediators G (s.erase a) x) ≤ 2) :
      2 ≤ #(mediators G (s.erase a) x) ∧
      ∃ v ∈ mediators G s a, v ∈ mediators G s x := by
    obtain ⟨ne,hs⟩ := mem_erase.mp hx
    have hi := bad x hs ne da
    have keep := card_le_card (keep_mediators (G := G) a x s)
    have eq := card_sdiff_add_card_inter (mediators G s x) (mediators G s a)
    have one := card_le_card (show mediators G s x ∩ mediators G s a ⊆ mediators G s a
      from inter_subset_right)
    have pos : 0 < #(mediators G s x ∩ mediators G s a) := by omega
    obtain ⟨v,hv⟩ := card_pos.mp pos
    exact ⟨by omega,v,(mem_inter.mp hv).2,(mem_inter.mp hv).1⟩
  have he := card_erase_of_mem ha
  obtain ⟨x,hx,dx⟩ := thin sm no (card_pos.mp (by omega : 0 < #(s.erase a)))
    (prop _ (card_erase_le))
  obtain ⟨lo,v,hv,vx⟩ := lost x hx dx
  obtain ⟨y,hy,ne,dy⟩ := second_branch sm no (by omega : 2 * #(s.erase a) < Fintype.card V) hx lo
  obtain ⟨_,w,hw,wy⟩ := lost y hy dy
  have eq := card_le_one.mp (show #(mediators G s a) ≤ 1 by omega) v hv w hw
  subst w
  obtain ⟨z,hz⟩ := (via_iff (x := ⟨a,ha⟩)).mp hv
  have uniq (b : V) (hb : b ∈ s.erase a) (vb : v ∈ mediators G s b) : b = z.val := by
    obtain ⟨off,hs⟩ := mem_erase.mp hb
    have e := (G.mem_neighborFinset _ _).mp (mem_filter.mp vb).1
    exact congrArg Subtype.val ((hz.only ⟨b,hs⟩ e).resolve_left
      (fun hh => off (congrArg Subtype.val hh)))
  exact ne ((uniq _ hy wy).trans (uniq _ hx vx).symm)

/-- The outside vertices needed for this projection already take up
more than half of the graph when all but one branch have degree at least three. -/
theorem room (no : ¬ Power G) (ha : a ∈ s) (big : 1 < #s)
    (dense : ∀ x ∈ s, x ≠ a → 3 ≤ #(mediators G s x)) : 2 * #s < Fintype.card V := by
  classical
  obtain ⟨b,hb,ne⟩ := exists_mem_ne big a
  have many := dense b hb ne
  have mins : 3 < #s := by
    have hb' := (projection G s).degree_lt_card_verts (⟨b,hb⟩ : ↥s)
    rw [degree_projection no,Fintype.card_coe] at hb'
    exact lt_of_le_of_lt many hb'
  let t := (univ \ s).filter (fun v => hits G v s = 2)
  have low (x) (hx : x ∈ s.erase a) : 3 ≤ hits G x t := by
    have eq : mediators G s x = G.neighborFinset x ∩ t := by
      ext v
      simp [mediators,t,and_assoc]
    have h := dense x (mem_erase.mp hx).2 (mem_erase.mp hx).1
    rw [eq] at h
    exact h
  have hh := sum_le_sum low
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem ha,flip_sum] at hh
  have hi (v) (hv : v ∈ t) : hits G v (s.erase a) ≤ 2 :=
    (hit_mono G v (erase_subset _ _)).trans (mem_filter.mp hv).2.le
  have hm := sum_le_sum hi
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at hm
  have ht : #t ≤ #(univ \ s) := card_le_card (filter_subset _ _)
  have size := card_sdiff_add_card_eq_card (subset_univ s)
  rw [card_univ] at size
  omega

theorem two_branches (sm : Smaller V) (no : ¬ Power G) (big : 1 < #s) :
    ∃ a ∈ s, ∃ b ∈ s, b ≠ a ∧ #(mediators G s a) ≤ 2 ∧ #(mediators G s b) ≤ 2 := by
  by_cases hu : s = univ
  · obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp big
    exact ⟨x,hx,y,hy,ne.symm,by simp [mediators,hu],by simp [mediators,hu]⟩
  obtain ⟨a,ha,da⟩ := thin sm no (card_pos.mp (by omega : 0 < #s)) hu
  by_cases small : 2 * #s < Fintype.card V
  · exact two_branches_small sm no big small
  refine ⟨a,ha,?_⟩
  by_contra! bad
  exact small (room no ha big (fun x hx ne => bad x hx ne da))

/-- There are at least two such hubs as soon as there are two high
vertices. Every neighbor in either private pair has degree three by
independence, and a private neighbor cannot serve both hubs. -/
theorem two_hubs (h : Critical G) (sm : Smaller V) (no : ¬ Power G) (big : 1 < #(high G)) :
    ∃ a ∈ high G, ∃ b ∈ high G, b ≠ a ∧ PrivatePair G a ∧ PrivatePair G b := by
  obtain ⟨a,ha,b,hb,ne,da,db⟩ := two_branches sm no big
  exact ⟨a,ha,b,hb,ne,private_at h ha da,private_at h hb db⟩

end
end Erdos64.Core

#print axioms Erdos64.Core.twin_power
#print axioms Erdos64.Core.second_branch
#print axioms Erdos64.Core.two_branches
#print axioms Erdos64.Core.two_hubs
