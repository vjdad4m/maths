import TwoStep

/-!
# Cubic pairs and their higher-degree neighbors

The exclusion of an order-minimal counterexample uses a simple graph on
the higher-degree vertices. The separate description by oriented triangles
uses only subgraph criticality and the absence of power-of-two cycles.
-/
namespace Erdos64.Core
open SimpleGraph Finset
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The subgraph induced by the cubic vertices is a matching covering them. -/
def Paired (G : SimpleGraph V) [DecidableRel G.Adj] :=
  ∀ x ∈ cubic G, hits G x (cubic G) = 1

theorem high_degree (h : Critical G) {a : V} (ha : a ∈ high G) : 4 ≤ G.degree a := by
  have := h.floor a
  have hn : G.degree a ≠ 3 := mt (mem_cubic G _).mpr (mem_sdiff.mp ha).2
  omega

theorem low_neighbor (h : Critical G) {a x : V} (ha : a ∈ high G) (e : G.Adj a x) :
    x ∈ cubic G := by
  by_contra bad
  exact independent h ha (show x ∈ high G from mem_sdiff.mpr ⟨mem_univ _,bad⟩) e

theorem split_hits {x : V} (hx : x ∈ cubic G) :
    hits G x (high G) + hits G x (cubic G) = 3 := by
  have hs : G.neighborFinset x ∩ high G = G.neighborFinset x \ cubic G := by
    ext; simp [high]
  rw [hits,hits,hs,card_sdiff_add_card_inter,G.card_neighborFinset_eq_degree,(mem_cubic G _).mp hx]

theorem cubic_contact (h : Critical G) (a : V) : 1 ≤ hits G a (cubic G) := by
  have hp : ({a} : Finset V) ≠ univ := by
    intro hh
    have := card_le_card (subset_univ (G.neighborFinset a))
    rw [G.card_neighborFinset_eq_degree,← hh,card_singleton] at this
    have := h.floor a
    omega
  obtain ⟨v,_,hv⟩ := loss h (singleton_nonempty a) hp
  rw [hit_formula,sum_singleton] at hv
  have := h.floor v
  split at hv
  · rename_i e
    exact card_pos.mpr ⟨v,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,
      (mem_cubic G _).mpr (by omega)⟩⟩
  · omega

/-- Two distinct neighbors with no other higher-degree contact. -/
def PrivatePair (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :=
  ∃ x y, x ≠ y ∧ G.Adj a x ∧ G.Adj a y ∧
    hits G x (high G) = 1 ∧ hits G y (high G) = 1

theorem private_at (h : Critical G) {a : V} (ha : a ∈ high G)
    (hs : #(mediators G (high G) a) ≤ 2) : PrivatePair G a := by
  let t := G.neighborFinset a \ mediators G (high G) a
  have big : 1 < #t := by
    have hh := card_sdiff_add_card_inter (G.neighborFinset a) (mediators G (high G) a)
    have sub : mediators G (high G) a ⊆ G.neighborFinset a := filter_subset _ _
    rw [G.card_neighborFinset_eq_degree,inter_eq_right.mpr sub] at hh
    have := high_degree h ha
    unfold t
    omega
  have outside (x) (hx : x ∈ t) : G.Adj a x ∧ hits G x (high G) = 1 := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
    have e := (G.mem_neighborFinset _ _).mp h1
    have hc := low_neighbor h ha e
    have off : x ∉ high G := fun he => (mem_sdiff.mp he).2 hc
    have hne : hits G x (high G) ≠ 2 := fun k => h2 (mem_filter.mpr ⟨h1,off,k⟩)
    have pos : 0 < hits G x (high G) :=
      card_pos.mpr ⟨a,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,ha⟩⟩
    have := split_hits hc
    have := cubic_contact h x
    exact ⟨e,by omega⟩
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp big
  exact ⟨x,y,ne,(outside x hx).1,(outside y hy).1,(outside x hx).2,(outside y hy).2⟩

/-- There must be a high vertex with at least two different cubic neighbors
having no other high neighbor. Thus at least two cubic vertices have internal
degree two, possibly in the same component. -/
theorem two_private (h : Critical G) (sm : Smaller V) (no : ¬ Power G)
    (hn : (high G).Nonempty) :
    ∃ a ∈ high G, ∃ x y, x ≠ y ∧ G.Adj a x ∧ G.Adj a y ∧
      hits G x (high G) = 1 ∧ hits G y (high G) = 1 := by
  have hp : high G ≠ univ := by
    obtain ⟨a,ha⟩ := hn
    obtain ⟨x,hx⟩ := card_pos.mp (cubic_contact h a)
    exact fun he => (mem_sdiff.mp (he.symm ▸ mem_univ x : x ∈ high G)).2 (mem_inter.mp hx).2
  obtain ⟨a,ha,hs⟩ := thin sm no hn hp
  exact ⟨a,ha,private_at h ha hs⟩

theorem paired_power [Nonempty V] (h : Critical G) (sm : Smaller V) (pr : Paired G) :
    Power G := by
  by_contra no
  have hn : (high G).Nonempty := by
    obtain ⟨a⟩ := ‹Nonempty V›
    by_contra empty
    have hc : a ∈ cubic G := by
      by_contra bad
      exact empty ⟨a,mem_sdiff.mpr ⟨mem_univ _,bad⟩⟩
    have hs := split_hits hc
    rw [pr a hc,hits,not_nonempty_iff_eq_empty.mp empty,inter_empty,card_empty] at hs
    omega
  obtain ⟨_,ha,x,_,_,e,_,hx,_⟩ := two_private h sm no hn
  have hc := low_neighbor h ha e
  have := split_hits hc
  rw [hx,pr x hc] at this
  omega

theorem mate_unique (pr : Paired G) {x y z : V} (hx : x ∈ cubic G)
    (hy : y ∈ cubic G) (hz : z ∈ cubic G) (xy : G.Adj x y) (xz : G.Adj x z) : y = z :=
  card_le_one.mp (pr x hx).le _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,hy⟩)
    _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xz,hz⟩)

theorem pair_hub (h : Critical G) (pr : Paired G) {x y : V} (hx : x ∈ cubic G)
    (hy : y ∈ cubic G) (xy : G.Adj x y) : ∃ a, G.degree a = 4 ∧ G.Adj a x ∧ G.Adj a y := by
  apply pair h xy
  intro v hv w hw e
  simp only [mem_insert,mem_singleton] at hv ⊢
  rcases hv with rfl | rfl
  · exact Or.inr (mate_unique pr hx hw hy e xy)
  · exact Or.inl (mate_unique pr hy hw hx e xy.symm)

/-- An incoming arc is indexed by the cubic vertex at the head end.
Its mate must also touch the head. -/
def incoming (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :=
  (G.neighborFinset a).filter (fun x => ∃ y ∈ cubic G, G.Adj a y ∧ G.Adj x y)

def outgoing (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :=
  G.neighborFinset a \ incoming G a

omit [DecidableEq V] in
theorem incoming_spec {a x : V} : x ∈ incoming G a ↔
    G.Adj a x ∧ ∃ y ∈ cubic G, G.Adj a y ∧ G.Adj x y := by
  rw [incoming,mem_filter,G.mem_neighborFinset]

theorem has_head (h : Critical G) (pr : Paired G) {x : V} (hx : x ∈ cubic G) :
    ∃ a ∈ high G, x ∈ incoming G a := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < hits G x (cubic G) by rw [pr x hx]; decide)
  rw [mem_inter,G.mem_neighborFinset] at hy
  obtain ⟨a,ha,ax,ay⟩ := pair_hub h pr hx hy.2 hy.1
  exact ⟨a,by simp [high,mem_cubic,ha],incoming_spec.mpr ⟨ax,y,hy.2,ay,hy.1⟩⟩

theorem head_unique (no : ¬ Power G) (pr : Paired G) {a b x : V} (hx : x ∈ cubic G)
    (ha : x ∈ incoming G a) (hb : x ∈ incoming G b) : a = b := by
  obtain ⟨ax,y,hy,ay,xy⟩ := incoming_spec.mp ha
  obtain ⟨bx,z,hz,bz,xz⟩ := incoming_spec.mp hb
  have eq := mate_unique pr hx hy hz xy xz
  subst z
  by_contra ne
  exact no (square ne xy.ne ax bx ay bz)

theorem head_degree (h : Critical G) (pr : Paired G) (no : ¬ Power G)
    {a : V} (ha : a ∈ high G) (hn : (incoming G a).Nonempty) : G.degree a = 4 := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨ax,y,hy,ay,xy⟩ := incoming_spec.mp hx
  have hc := low_neighbor h ha ax
  obtain ⟨b,hb,bx,by'⟩ := pair_hub h pr hc hy xy
  rw [head_unique no pr hc hx (incoming_spec.mpr ⟨bx,y,hy,by',xy⟩)]
  exact hb

/-- A degree-four head cannot contain two different pairs. The outside
cubic contact provided by the star lemma would need a fifth edge. -/
theorem two_ports (h : Critical G) (pr : Paired G) (no : ¬ Power G)
    {a : V} (ha : a ∈ high G) {x : V} (hx : x ∈ incoming G a) :
    ∃ y, incoming G a = {x,y} ∧ G.Adj x y := by
  obtain ⟨ax,y,hy,ay,xy⟩ := incoming_spec.mp hx
  have cx := low_neighbor h ha ax
  have iy := incoming_spec.mpr (show G.Adj a y ∧ ∃ z ∈ cubic G, G.Adj a z ∧ G.Adj y z
    from ⟨ay,x,cx,ax,xy.symm⟩)
  refine ⟨y,Subset.antisymm ?_ (insert_subset hx (singleton_subset_iff.mpr iy)),xy⟩
  intro z hz
  rw [mem_insert,mem_singleton]
  by_contra! ne
  obtain ⟨az,w,cw,aw,zw⟩ := incoming_spec.mp hz
  have cz := low_neighbor h ha az
  have wx : w ≠ x := by
    rintro rfl
    exact ne.2 (mate_unique pr cx cz hy zw.symm xy)
  have wy : w ≠ y := by
    rintro rfl
    exact ne.1 (mate_unique pr hy cz cx zw.symm xy.symm)
  obtain ⟨b,c,ab,bc,_,ac,hc⟩ := star h (fun v p hp eq => no ⟨2,v,p,le_rfl,hp,eq⟩) a
  have out : b ∉ incoming G a := by
    intro hb
    obtain ⟨_,d,cd,ad,bd⟩ := incoming_spec.mp hb
    have eq := mate_unique pr (low_neighbor h ha ab) cd ((mem_cubic G c).mpr hc) bd bc
    exact ac (eq ▸ ad)
  have bx : b ≠ x := fun e => out (e.symm ▸ hx)
  have by' : b ≠ y := fun e => out (e.symm ▸ iy)
  have bz : b ≠ z := fun e => out (e.symm ▸ hz)
  have bw : b ≠ w := by
    rintro rfl
    exact out (incoming_spec.mpr ⟨aw,z,cz,az,zw.symm⟩)
  have sub : ({b,w,z,x,y} : Finset V) ⊆ G.neighborFinset a := by
    simp [insert_subset_iff,ab,ax,ay,az,aw]
  have bound := card_le_card sub
  rw [G.card_neighborFinset_eq_degree,head_degree h pr no ha ⟨x,hx⟩] at bound
  simp [bx,by',bz,bw,wx,wy,zw.ne.symm,ne.1,ne.2,xy.ne] at bound

theorem head_count (h : Critical G) (pr : Paired G) (no : ¬ Power G) :
    ∑ a ∈ high G, #(incoming G a) = #(cubic G) := by
  have row (a) (ha : a ∈ high G) :
      #(incoming G a) = ∑ x ∈ cubic G, if x ∈ incoming G a then 1 else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
    congr 1
    ext x
    rw [mem_filter]
    exact ⟨fun hx => ⟨low_neighbor h ha (incoming_spec.mp hx).1,hx⟩,And.right⟩
  have col (x) (hx : x ∈ cubic G) :
      (∑ a ∈ high G, if x ∈ incoming G a then 1 else 0) = 1 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_eq_one]
    obtain ⟨a,ha,ix⟩ := has_head h pr hx
    refine ⟨a,?_⟩
    ext b
    rw [mem_filter,mem_singleton]
    exact ⟨fun hb => head_unique no pr hx hb.2 ix,by rintro rfl; exact ⟨ha,ix⟩⟩
  rw [sum_congr rfl row,sum_comm,sum_congr rfl col,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]

theorem hub_balance (h : Critical G) (pr : Paired G) (no : ¬ Power G) :
    #(cubic G) = 2 * #(high G) ∧
    ∀ a ∈ high G, G.degree a = 4 ∧ #(incoming G a) = 2 ∧ #(outgoing G a) = 2 := by
  have lo : 2 * #(high G) ≤ #(cubic G) := by
    have eq := balance h
    rw [mass,sum_congr rfl pr,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at eq
    omega
  have cap (a) (ha : a ∈ high G) : #(incoming G a) ≤ 2 := by
    rcases (incoming G a).eq_empty_or_nonempty with he | ⟨x,hx⟩
    · simp [he]
    obtain ⟨y,eq,e⟩ := two_ports h pr no ha hx
    simp [eq,e.ne]
  have tot : ∑ _a ∈ high G, (2 : ℕ) = 2 * #(high G) := by
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
  have hi := sum_le_sum cap
  rw [head_count h pr no,tot] at hi
  refine ⟨le_antisymm hi lo,?_⟩
  intro a ha
  have eq : #(incoming G a) = 2 := by
    by_contra ne
    have lt := sum_lt_sum cap ⟨a,ha,lt_of_le_of_ne (cap a ha) ne⟩
    rw [head_count h pr no,tot] at lt
    omega
  have deg := head_degree h pr no ha (card_pos.mp (by omega))
  refine ⟨deg,eq,?_⟩
  have sub : incoming G a ⊆ G.neighborFinset a := filter_subset _ _
  have hh := card_sdiff_add_card_eq_card sub
  rw [eq,G.card_neighborFinset_eq_degree,deg] at hh
  unfold outgoing
  omega

/-- Arcs are indexed by cubic vertices. The head is the hub of the
triangle containing the vertex, the tail is its external neighbor. -/
def Arc (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (a b : ↥(high G)) :=
  x ∈ outgoing G a.val ∧ x ∈ incoming G b.val

theorem arc_via (h : Critical G) (pr : Paired G) {x : V} {a b : ↥(high G)}
    (e : Arc G x a b) : Via G (high G) a b x := by
  obtain ⟨ha,out⟩ := mem_sdiff.mp e.1
  have ax := (G.mem_neighborFinset _ _).mp ha
  have bx := (incoming_spec.mp e.2).1
  have cx := low_neighbor h a.property ax
  have ne : a.val ≠ b.val := fun eq => out (eq.symm ▸ e.2)
  have eq : ({a.val,b.val} : Finset V) = G.neighborFinset x ∩ high G := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ax.symm,a.property⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr bx.symm,b.property⟩))
    have := split_hits cx
    rw [pr _ cx] at this
    unfold hits at this
    rw [card_insert_of_not_mem (by simpa using ne),card_singleton]
    omega
  refine ⟨fun hh => ne (congrArg Subtype.val hh),fun hh => (mem_sdiff.mp hh).2 cx,ax,bx,?_⟩
  intro z ez
  have hz := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ez.symm,z.property⟩
  rw [← eq,mem_insert,mem_singleton] at hz
  exact hz.imp Subtype.ext Subtype.ext

theorem endpoints (h : Critical G) (pr : Paired G) (no : ¬ Power G)
    {x : V} (hx : x ∈ cubic G) :
    ∃ a b : ↥(high G), Arc G x a b ∧ a ≠ b ∧
      ∀ c d, Arc G x c d → c = a ∧ d = b := by
  obtain ⟨b,hb,ib⟩ := has_head h pr hx
  have tw := split_hits hx
  rw [pr _ hx] at tw
  obtain ⟨a,ha,ne⟩ := exists_mem_ne (show 1 < hits G x (high G) by omega) b
  rw [mem_inter,G.mem_neighborFinset] at ha
  have e : Arc G x ⟨a,ha.2⟩ ⟨b,hb⟩ :=
    ⟨mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ha.1.symm,
      fun f => ne (head_unique no pr hx f ib)⟩,ib⟩
  have k := arc_via h pr e
  refine ⟨_,_,e,k.apart,?_⟩
  intro c d cd
  have eq : d = ⟨b,hb⟩ := Subtype.ext (head_unique no pr hx cd.2 ib)
  subst d
  have m := arc_via h pr cd
  exact ⟨(k.only _ m.first).resolve_right m.apart,rfl⟩

/-- Reversing an arc is just as forbidden as a second arc in the same direction.
Either situation gives two middle vertices for the same unordered pair. -/
theorem no_parallel (h : Critical G) (pr : Paired G) (no : ¬ Power G)
    {x y : V} {a b : ↥(high G)} (e : Arc G x a b)
    (f : Arc G y a b ∨ Arc G y b a) : x = y := by
  rcases f with f | f
  · exact Via.unique no (arc_via h pr e) (arc_via h pr f)
  have v := arc_via h pr f
  exact Via.unique no (arc_via h pr e)
    ⟨v.apart.symm,v.out,v.last,v.first,fun z hz => (v.only z hz).symm⟩

theorem forget_arrows (h : Critical G) (pr : Paired G) (no : ¬ Power G)
    (a b : ↥(high G)) :
    (projection G (high G)).Adj a b ↔ ∃ x, Arc G x a b ∨ Arc G x b a := by
  constructor
  · rintro ⟨x,v⟩
    obtain ⟨c,d,e,_⟩ := endpoints h pr no (low_neighbor h a.property v.first)
    have eq := v.edge (arc_via h pr e)
    rw [Sym2.eq_iff] at eq
    rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨x,Or.inl e⟩
    · exact ⟨x,Or.inr e⟩
  rintro ⟨x,e|e⟩
  · exact ⟨x,arc_via h pr e⟩
  · exact (projection G (high G)).symm ⟨x,arc_via h pr e⟩

end
end Erdos64.Core

#print axioms Erdos64.Core.two_private
#print axioms Erdos64.Core.paired_power
#print axioms Erdos64.Core.two_ports
#print axioms Erdos64.Core.hub_balance
#print axioms Erdos64.Core.endpoints
#print axioms Erdos64.Core.no_parallel
#print axioms Erdos64.Core.forget_arrows
