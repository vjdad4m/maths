import SubcubicCover

/-! Finite subcubic isolate-free graphs satisfy 3 γ_t ≤ 2 γ_dR.
Private pairs of 2-defenders form an auxiliary subcubic graph. Its
independent set allows defenders to be omitted; its matching saves external
guards by using one common neighbor for two defenders at once. -/
namespace DoubleRomanTotal
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def DoubleRoman (f : V → ℕ) : Prop :=
  (∀ v, f v ≤ 3) ∧
  (∀ v, f v=0 → (∃ w, G.Adj v w ∧ f w=3) ∨
    ∃ x y, x≠y ∧ G.Adj v x ∧ G.Adj v y ∧ f x=2 ∧ f y=2) ∧
  ∀ v, f v=1 → ∃ w, G.Adj v w ∧ 2≤f w

def TotalDom (D : Finset V) := ∀ v, ∃ d∈D, G.Adj v d
noncomputable def totalNumber := sInf {n | ∃ D : Finset V, TotalDom G D ∧ D.card=n}
noncomputable def doubleNumber := sInf {n | ∃ f : V → ℕ, DoubleRoman G f ∧ (∑ x, f x)=n}

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem erase_ones (f : V → ℕ) (hf : DoubleRoman G f) :
    ∃ g : V → ℕ, DoubleRoman G g ∧ (∀ x, g x≠1) ∧ (∑ x, g x)≤∑ x, f x := by
  classical
  let L := univ.filter fun x => f x=1
  have guard (v : L) : ∃ w, G.Adj v.val w ∧ 2≤f w := hf.2.2 _ (mem_filter.mp v.2).2
  choose p hp hval using guard
  let B := univ.image p
  have bh {x : V} (hx : x∈B) : 2≤f x := by obtain ⟨v,_,rfl⟩ := mem_image.mp hx; exact hval v
  let g (x : V) := if f x=1 then 0 else if x∈B then 3 else f x
  have ge {x : V} (h : 2≤f x) : f x≤g x := by
    have hh := hf.1 x; by_cases b : x∈B <;> simp [g,b,show f x≠1 by omega,hf.1]
  have bounded (x : V) : g x≤3 := by by_cases h : f x=1 <;> by_cases b : x∈B <;> simp [g,h,b,hf.1]
  have no1 (x : V) : g x≠1 := by by_cases h : f x=1 <;> by_cases b : x∈B <;> simp [g,h,b]
  have same3 {x : V} (h : f x=3) : g x=3 := by have := ge (x:=x) (by omega); have := bounded x; omega
  have new0 (v : V) (hv : g v=0) :
      (∃ w, G.Adj v w ∧ g w=3) ∨ ∃ x y, x≠y ∧ G.Adj v x ∧ G.Adj v y ∧ g x=2 ∧ g y=2 := by
    by_cases h1 : f v=1
    · let u : L := ⟨v,mem_filter.mpr ⟨mem_univ _,h1⟩⟩
      have hh := hval u
      have b : p u∈B := mem_image.mpr ⟨u,mem_univ _,rfl⟩
      exact Or.inl ⟨p u,hp u,by simp [g,show f (p u)≠1 by omega,b]⟩
    · have h0 : f v=0 := by by_contra hn; have := ge (x:=v) (by omega); omega
      rcases hf.2.1 v h0 with ⟨w,hw,hw3⟩|⟨x,y,hxy,ax,ay,fx,fy⟩
      · exact Or.inl ⟨w,hw,same3 hw3⟩
      · by_cases gx : g x=3
        · exact Or.inl ⟨x,ax,gx⟩
        by_cases gy : g y=3
        · exact Or.inl ⟨y,ay,gy⟩
        have lx := ge (x:=x) (by omega); have ly := ge (x:=y) (by omega)
        have ux := bounded x; have uy := bounded y
        exact Or.inr ⟨x,y,hxy,ax,ay,by omega,by omega⟩
  have size : B.card≤L.card := by
    have h : B.card≤(univ : Finset L).card := card_image_le
    simpa only [card_univ,Fintype.card_coe] using h
  have w : (∑ x, g x)+L.card ≤ (∑ x, f x)+B.card := by
    have Ls : L.card=∑ x, if f x=1 then 1 else 0 := by simp [L]
    have Bs : B.card=∑ x : V, if x∈B then 1 else 0 := by simp
    rw [Ls,Bs,←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum; intro x _
    by_cases h1 : f x=1 <;> by_cases b : x∈B <;> simp [g,h1,b]
    exact bh b
  exact ⟨g,⟨bounded,new0,fun x h => False.elim (no1 x h)⟩,no1,by omega⟩

private def pairs {T Z : Type*} (a b : Z → T) (ne : ∀z, a z≠b z) : SimpleGraph T where
  Adj x y := ∃ z, (a z=x ∧ b z=y) ∨ (a z=y ∧ b z=x)
  symm := ⟨by grind⟩
  loopless := ⟨by rintro x ⟨z,h|h⟩ <;> exact ne z (h.1.trans h.2.symm)⟩

theorem transform (hd : ∀ v, G.degree v≤3) (hn : ∀ v, ∃ w, G.Adj v w)
    (f : V → ℕ) (hf : DoubleRoman G f) (no1 : ∀ v, f v≠1) :
    ∃ D : Finset V, TotalDom G D ∧ 3*D.card≤2*(∑ x, f x) := by
  classical
  let L (n : ℕ) := univ.filter fun x => f x=n
  let T := L 2
  let F := L 3
  let Z := univ.filter fun z => f z=0 ∧ ¬∃ w, G.Adj z w ∧ f w=3
  have chooseTwo (z : Z) : ∃ a b : T, a≠b ∧ G.Adj z.val a.val ∧ G.Adj z.val b.val := by
    obtain ⟨h0,h3⟩ := (mem_filter.mp z.2).2
    obtain ⟨a,b,ab,ha,hb,fa,fb⟩ := (hf.2.1 z h0).resolve_left h3
    exact ⟨⟨a,mem_filter.mpr ⟨mem_univ _,fa⟩⟩,⟨b,mem_filter.mpr ⟨mem_univ _,fb⟩⟩,
      fun he => ab (congrArg Subtype.val he),ha,hb⟩
  choose a b ab ha hb using chooseTwo
  let H := pairs a b ab
  have hdH (x : T) : H.degree x≤3 := by
    let N := H.neighborFinset x
    have existsMid (y : N) : ∃ z : Z, ((a z=x ∧ b z=y.val) ∨ (a z=y.val ∧ b z=x)) :=
      (H.mem_neighborFinset _ _).mp y.2
    choose mid ends using existsMid
    have glow (y : N) : G.Adj x.val (mid y).val := by
      rcases ends y with ⟨ax,_⟩|⟨_,bx⟩
      · simpa only [←ax] using (ha (mid y)).symm
      · simpa only [←bx] using (hb (mid y)).symm
    let em (y : N) : ↥(G.neighborFinset x.val) := ⟨(mid y).val,(G.mem_neighborFinset _ _).mpr (glow y)⟩
    have inj : Function.Injective em := by
      intro y w he
      have he' : (mid y).val=(mid w).val := congrArg (fun z : ↥(G.neighborFinset x.val) => z.val) he
      have eq : mid y=mid w := Subtype.ext he'
      have byy := ends y; have bww := ends w; rw [←eq] at bww
      have distinct := ab (mid y)
      apply Subtype.ext
      grind
    have hsize := Fintype.card_le_of_injective em inj
    simp only [Fintype.card_coe] at hsize
    exact hsize.trans (hd x.val)
  obtain ⟨M,I,valid,matchM,ind,pack⟩ := SubcubicCover.witnesses H hdH
  choose nbr hnb using hn
  let C := (univ : Finset T) \ I
  let U := (univ : Finset T) \ SubcubicCover.used M
  have midFor (e : M) : ∃ z : Z, e.val={a z,b z} := by
    obtain ⟨x,y,⟨z,hh⟩,eq⟩ := (SubcubicCover.edge_iff H _).mp (valid e.2)
    rcases hh with ⟨ax,by'⟩|⟨ay,bx⟩
    · exact ⟨z,by rw [ax,by']; exact eq⟩
    · exact ⟨z,by rw [ay,bx,pair_comm]; exact eq⟩
  choose mid Edge using midFor
  let MC := (univ : Finset M).image fun e => (mid e).val
  let UC := U.image fun x => nbr x.val
  let CD := C.image Subtype.val
  let D := (F ∪ F.image nbr) ∪ (CD ∪ (MC∪UC))
  have inF {v : V} (h : f v=3) : v∈D := mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  have inC {x : T} (h : x∉I) : x.val∈D := mem_union_right _ (mem_union_left _
    (mem_image.mpr ⟨x,mem_sdiff.mpr ⟨mem_univ _,h⟩,rfl⟩))
  have total : TotalDom G D := by
    intro v
    by_cases h3 : f v=3
    · have hF : v∈F := mem_filter.mpr ⟨mem_univ _,h3⟩
      exact ⟨nbr v,mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨v,hF,rfl⟩)),hnb v⟩
    by_cases h2 : f v=2
    · let x : T := ⟨v,mem_filter.mpr ⟨mem_univ _,h2⟩⟩
      by_cases h : x∈SubcubicCover.used M
      · obtain ⟨e,he,hx⟩ := mem_biUnion.mp h
        let w : M := ⟨e,he⟩
        have mem : (mid w).val∈D := mem_union_right _ (mem_union_right _
          (mem_union_left _ (mem_image.mpr ⟨w,mem_univ _,rfl⟩)))
        change x∈w.val at hx
        rw [Edge w] at hx
        rcases (by simpa using hx : x=a (mid w) ∨ x=b (mid w)) with ea|eb
        · exact ⟨_,mem,show G.Adj x.val _ from ea ▸ (ha (mid w)).symm⟩
        · exact ⟨_,mem,show G.Adj x.val _ from eb ▸ (hb (mid w)).symm⟩
      · have hu : x∈U := mem_sdiff.mpr ⟨mem_univ _,h⟩
        exact ⟨nbr v,mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨x,hu,rfl⟩))),hnb v⟩
    have h0 : f v=0 := by have := no1 v; have := hf.1 v; omega
    by_cases g3 : ∃ w, G.Adj v w ∧ f w=3
    · obtain ⟨w,hw,fw⟩ := g3; exact ⟨w,inF fw,hw⟩
    · let z : Z := ⟨v,mem_filter.mpr ⟨mem_univ _,h0,g3⟩⟩
      by_cases ea : a z∈I
      · have eb : b z∉I := fun h => ind _ ea _ h ⟨z,Or.inl ⟨rfl,rfl⟩⟩
        exact ⟨_,inC eb,hb z⟩
      · exact ⟨_,inC ea,ha z⟩
  refine ⟨D,total,?_⟩
  have dc : D.card ≤ F.card+(F.image nbr).card+(CD.card+(MC.card+UC.card)) := by
    calc D.card ≤ (F ∪ F.image nbr).card+(CD ∪ (MC∪UC)).card := card_union_le ..
         _ ≤ _ := Nat.add_le_add (card_union_le ..) ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _))
  have fsize : (F.image nbr).card ≤ F.card := card_image_le
  have csize : CD.card≤C.card := card_image_le
  have msize : MC.card≤M.card := by
    have h : MC.card≤(univ : Finset M).card := card_image_le
    simpa only [card_univ,Fintype.card_coe] using h
  have usize : UC.card≤U.card := card_image_le
  have ct : C.card+I.card=T.card := (card_sdiff_add_card_eq_card (subset_univ _)).trans (by simp)
  have sizeUsed : (SubcubicCover.used M).card=2*M.card := by
    have h : (M : Set (Finset T)).PairwiseDisjoint id := fun _ he _ hf ne => matchM _ he _ hf ne
    rw [show (SubcubicCover.used M).card=∑ e∈M,e.card from card_biUnion h]
    rw [sum_congr rfl fun e he => SubcubicCover.pair_card H (valid he)]
    simp [Nat.mul_comm]
  have ut : U.card+(SubcubicCover.used M).card=T.card :=
    (card_sdiff_add_card_eq_card (subset_univ _)).trans (by simp)
  have layer (n : ℕ) : (L n).card=∑ x, if f x=n then 1 else 0 := by simp [L]
  have weight : (∑ x, f x)=2*T.card+3*F.card := by
    dsimp only [T,F]; rw [layer,layer,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl; intro x _
    have h : f x=0 ∨ f x=2 ∨ f x=3 := by have := no1 x; have := hf.1 x; omega
    rcases h with hh|hh|hh <;> simp [hh]
  simp only [Fintype.card_coe] at pack
  omega

theorem normalized_445 (hd : ∀ v, G.degree v≤3) (hn : ∀ v, ∃ w, G.Adj v w) :
    3*totalNumber G ≤ 2*doubleNumber G := by
  have top : DoubleRoman G (fun _ => 3) := by simp [DoubleRoman]
  obtain ⟨f,hf,hw⟩ := Nat.sInf_mem (s:={n | ∃ f : V → ℕ, DoubleRoman G f ∧ (∑ x, f x)=n})
    ⟨_,_,top,rfl⟩
  obtain ⟨g,hg,h1,cost⟩ := erase_ones G f hf
  obtain ⟨D,hD,dc⟩ := transform G hd hn g hg h1
  have lower : totalNumber G ≤ D.card := Nat.sInf_le (s:={n | ∃ D : Finset V, TotalDom G D ∧ D.card=n}) ⟨D,hD,rfl⟩
  change (∑ x, f x)=doubleNumber G at hw
  omega

/-- The factor 2/3 is sharp already on the connected two-vertex graph. -/
theorem sharp_K2 : totalNumber (⊤ : SimpleGraph Bool)=2 ∧ doubleNumber (⊤ : SimpleGraph Bool)=3 := by
  let K : SimpleGraph Bool := ⊤
  have adj : ∀ v, K.Adj v (!v) := by dsimp [K]; decide
  have noniso (v) : ∃ w, K.Adj v w := ⟨_,adj v⟩
  have dom : TotalDom K univ := fun v => ⟨_,mem_univ _,adj v⟩
  obtain ⟨D,hD,hw⟩ := Nat.sInf_mem (s:={n | ∃ D : Finset Bool, TotalDom K D ∧ D.card=n})
    ⟨_,univ,dom,rfl⟩
  have Dall : D=univ := by
    apply eq_univ_of_forall
    intro x; obtain ⟨d,hd,he⟩ := hD (!x)
    have hne : (!x) ≠ d := he.ne
    have ed : d=x := by cases x <;> cases d <;> simp_all
    simpa [ed] using hd
  change D.card=totalNumber K at hw
  have tn : totalNumber K=2 := by rw [←hw,Dall]; rfl
  let f (v : Bool) := if v then 3 else 0
  have hf : DoubleRoman K f := by unfold DoubleRoman; dsimp only [f,K]; decide
  have uw : doubleNumber K≤3 := Nat.sInf_le (s:={n | ∃ f : Bool → ℕ, DoubleRoman K f ∧ (∑ x, f x)=n})
    ⟨f,hf,by dsimp only [f]; decide⟩
  have deg : ∀ v, K.degree v≤3 := by dsimp only [K];decide
  have h := normalized_445 K deg noniso
  exact ⟨tn,show doubleNumber K=3 by omega⟩

#print axioms erase_ones
#print axioms transform
#print axioms normalized_445
#print axioms sharp_K2
end DoubleRomanTotal
