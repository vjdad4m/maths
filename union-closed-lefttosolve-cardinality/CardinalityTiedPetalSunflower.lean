import CardinalityTiedPetalPayment
import CardinalityGeneratedFamilies

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private def tiedPetalFrame (G : Finset V) (k : V) (r : ℕ) (A : Finset V) : ℤ :=
  framedGateScore G r A+(G.card:ℤ)*
    (contribution k A+(r:ℤ)*(if k∈A then 1 else -1))

private theorem tied_petal_frame_absent (G A : Finset V) (k : V) (r : ℕ)
    (aG : A⊆G) (ka : k∉A) :
    tiedPetalFrame G k r A =
      -(2*((G.card:ℤ)-(A.card:ℤ))*((r:ℤ)+(A.card:ℤ)+1)+(A.card:ℤ)) := by
  simp only [tiedPetalFrame,framedGateScore,memberBlockScore_formula,gateImbalance,
    inter_eq_left.mpr aG,contribution,if_neg ka]
  ring

private theorem tied_petal_frame_present (G K B : Finset V) (k : V) (r : ℕ)
    (kg : Disjoint K G) (bG : B⊆G) (kK : k∈K) :
    tiedPetalFrame G k r (K∪B) =
      2*(B.card:ℤ)*((r:ℤ)+(K.card:ℤ)+(B.card:ℤ))-((G.card:ℤ)-(B.card:ℤ)) := by
  have cap : (K∪B)∩G=B := by
    ext x
    constructor
    · intro m
      obtain ⟨ab,g⟩ := mem_inter.mp m
      exact (mem_union.mp ab).resolve_left (fun xK => disjoint_left.mp kg xK g)
    · intro b
      exact mem_inter.mpr ⟨mem_union_right _ b,bG b⟩
  have k : k∈K∪B := mem_union_left _ kK
  rw [tiedPetalFrame,framedGateScore,memberBlockScore_formula,gateImbalance,cap]
  simp only [contribution,if_pos k,card_union_of_disjoint (kg.mono Subset.rfl bG),Nat.cast_add]
  ring

set_option maxHeartbeats 1500000 in
/-- A nonempty core with any number of indivisible petals forces a
weighted witness, with no bound on petal size or ground-set size.
The block of a petal point is required to occur all-or-nothing. -/
theorem cardinalityWeighted_sunflower_tied_petals
    (F : Finset (Finset V)) (K G : Finset V) (k : V) (kK : k∈K)
    (gN : G.Nonempty) (kg : Disjoint K G)
    (P : V→Finset V) (covered : ∀ x∈G,x∈P x) (inside : ∀ x∈G,P x⊆G)
    (petal : ∀ x∈G,K∪P x∈F)
    (tied : ∀ A∈F,∀ x∈G, (x∈A → P x⊆A) ∧ (x∉A → Disjoint A (P x)))
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F)
    (guard : ∀ A∈F,(A∩K).Nonempty→K⊆A ∧ (A∩G).Nonempty) :
    ∃ x∈insert k G,0≤score F x := by
  classical
  let T := K∪G
  have kT : k∈T := mem_union_left _ kK
  have gT : G⊆T := subset_union_right
  have fibers (R : Finset V) :
      0≤∑ P∈pointTraceFamily F T R,tiedPetalFrame G k R.card P := by
    let H := pointTraceFamily F T R
    let J := H.filter (fun A => k∉A)
    let U := G.powerset.filter (fun B => K∪B∈H)
    have hT (P : Finset V) (p : P∈H) : P⊆T := by
      obtain ⟨A,_,rfl⟩ := mem_image.mp p
      exact inter_subset_right
    have guarded (P : Finset V) (p : P∈H) (hp : (P∩K).Nonempty) :
        K⊆P ∧ (P∩G).Nonempty := by
      obtain ⟨A,a,ae⟩ := mem_image.mp p
      have m (x : V) (xp : x∈P) : x∈A :=
        (mem_inter.mp (ae.symm ▸ xp)).1
      obtain ⟨x,xx⟩ := hp
      obtain ⟨xp,xk⟩ := mem_inter.mp xx
      obtain ⟨aK,aG⟩ := guard A (mem_filter.mp a).1 ⟨x,mem_inter.mpr ⟨m x xp,xk⟩⟩
      constructor
      · intro y yK
        exact ae ▸ mem_inter.mpr ⟨aK yK,mem_union_left _ yK⟩
      · obtain ⟨z,zg⟩ := aG
        obtain ⟨za,zG⟩ := mem_inter.mp zg
        exact ⟨z,mem_inter.mpr ⟨ae ▸ mem_inter.mpr ⟨za,gT zG⟩,zG⟩⟩
    have jG (A : Finset V) (a : A∈J) : A⊆G := by
      intro x xA
      obtain ⟨inH,kn⟩ := mem_filter.mp a
      rcases mem_union.mp (hT A inH xA) with xK|xG
      · exact False.elim (kn ((guarded A inH ⟨x,mem_inter.mpr ⟨xA,xK⟩⟩).1 kK))
      · exact xG
    have uG (B : Finset V) (b : B∈U) : B⊆G := mem_powerset.mp (mem_filter.mp b).1
    have cut (B : Finset V) (bG : B⊆G) : (K∪B)∩G=B := by
      ext x
      constructor
      · intro hx
        obtain ⟨m,xg⟩ := mem_inter.mp hx
        exact (mem_union.mp m).resolve_left (fun xk => disjoint_left.mp kg xk xg)
      · intro xb
        exact mem_inter.mpr ⟨mem_union_right _ xb,bG xb⟩
    have vInj : Set.InjOn (fun B : Finset V => K∪B) (↑U : Set (Finset V)) := by
      intro A a B b e
      change K∪A=K∪B at e
      calc
        A = (K∪A)∩G := (cut A (uG A a)).symm
        _ = (K∪B)∩G := by rw [e]
        _ = B := cut B (uG B b)
    have allH : H=J∪U.image (fun B => K∪B) := by
      ext A
      constructor
      · intro a
        by_cases ka : k∈A
        · have kk := (guarded A a ⟨k,mem_inter.mpr ⟨ka,kK⟩⟩).1
          have eq : K∪(A∩G)=A := by
            ext x
            constructor
            · intro h
              exact (mem_union.mp h).elim (fun w => kk w) (fun w => (mem_inter.mp w).1)
            · intro h
              rcases mem_union.mp (hT A a h) with e|e
              · exact mem_union_left _ e
              · exact mem_union_right _ (mem_inter.mpr ⟨h,e⟩)
          exact mem_union_right _ (mem_image.mpr ⟨A∩G,mem_filter.mpr
            ⟨mem_powerset.mpr inter_subset_right,eq.symm ▸ a⟩,eq⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨a,ka⟩)
      · intro a
        rcases mem_union.mp a with a|a
        · exact (mem_filter.mp a).1
        · obtain ⟨B,b,rfl⟩ := mem_image.mp a
          exact (mem_filter.mp b).2
    have jd : Disjoint J (U.image (fun B => K∪B)) := by
      apply disjoint_left.mpr
      intro A h p
      obtain ⟨B,_,rfl⟩ := mem_image.mp p
      exact (mem_filter.mp h).2 (mem_union_left _ kK)
    have append (A : Finset V) (a : A∈H) (x : V) (xG : x∈G) :
        A∪(K∪P x)∈H :=
      trace_add_internal_member F T R A (K∪P x) a (petal x xG)
        (union_subset subset_union_left ((inside x xG).trans gT)) cl
    have tieH (A : Finset V) (a : A∈H) (x : V) (xG : x∈G) (nx : x∉A) :
        Disjoint A (P x) := by
      obtain ⟨B,b,hBA⟩ := mem_image.mp a
      have nxB : x∉B := fun xb => nx (hBA ▸ mem_inter.mpr ⟨xb,gT xG⟩)
      exact ((tied B (mem_filter.mp b).1 x xG).2 nxB).mono
        (hBA ▸ inter_subset_left) Subset.rfl
    have wholeH (A : Finset V) (a : A∈H) (x : V) (xG : x∈G) (xA : x∈A) :
        P x⊆A := by
      obtain ⟨B,b,hBA⟩ := mem_image.mp a
      have xB : x∈B := (mem_inter.mp (hBA.symm ▸ xA)).1
      intro y yp
      exact hBA ▸ mem_inter.mpr ⟨(tied B (mem_filter.mp b).1 x xG).1 xB yp,gT (inside x xG yp)⟩
    have ins (A : Finset V) (a : A∈J) (x : V) (xG : x∈G) : A∪P x∈U := by
      have eq : A∪(K∪P x)=K∪(A∪P x) := by ac_rfl
      exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset (jG A a) (inside x xG)),
        eq ▸ append A (mem_filter.mp a).1 x xG⟩
    have self (A : Finset V) (a : A∈J) (an : A.Nonempty) : A∈U := by
      obtain ⟨x,xA⟩ := an
      have xG := jG A a xA
      have pa := wholeH A (mem_filter.mp a).1 x xG xA
      simpa only [union_eq_left.mpr pa] using ins A a x xG
    have up (B : Finset V) (b : B∈U) (x : V) (xG : x∈G) : B∪P x∈U := by
      have eq : (K∪B)∪(K∪P x)=K∪(B∪P x) := by
        ext z
        simp only [mem_union]
        tauto
      exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset (uG B b) (inside x xG)),
        eq ▸ append (K∪B) (mem_filter.mp b).2 x xG⟩
    have tieJ (A : Finset V) (a : A∈J) (x : V) (xG : x∈G) (nx : x∉A) :
        Disjoint A (P x) := tieH A (mem_filter.mp a).1 x xG nx
    have tieU (B : Finset V) (b : B∈U) (x : V) (xG : x∈G) (nx : x∉B) :
        Disjoint B (P x) := by
      have nkb : x∉K∪B := fun h => (mem_union.mp h).elim (fun yk => disjoint_left.mp kg yk xG) nx
      exact (tieH (K∪B) (mem_filter.mp b).2 x xG nkb).mono subset_union_right Subset.rfl
    have payable := sunflower_tied_abstract_fiber_budget J U G P R.card K.card
      (card_pos.mpr ⟨k,kK⟩) jG uG covered tieJ tieU (fun A a x xg _ => ins A a x xg) self up
    change 0≤∑ P∈H,tiedPetalFrame G k R.card P
    rw [allH,sum_union jd,sum_image vInj]
    have absent :
        (∑ A∈J,tiedPetalFrame G k R.card A)=
          ∑ A∈J,-(2*((G.card:ℤ)-(A.card:ℤ))*((R.card:ℤ)+(A.card:ℤ)+1)+(A.card:ℤ)) := by
      apply sum_congr rfl
      intro A a
      exact tied_petal_frame_absent G A k R.card (jG A a) (mem_filter.mp a).2
    have marked :
        (∑ B∈U,tiedPetalFrame G k R.card (K∪B))=
          ∑ B∈U,(2*(B.card:ℤ)*((R.card:ℤ)+(K.card:ℤ)+(B.card:ℤ))-((G.card:ℤ)-(B.card:ℤ))) := by
      apply sum_congr rfl
      intro B b
      exact tied_petal_frame_present G K B k R.card kg (uG B b) kK
    rw [absent,sum_neg_distrib,marked]
    omega
  have aggregate : 0≤(∑ x∈G,score F x)+(G.card:ℤ)*score F k := by
    rw [gate_aggregate_split_by_traces F T G gT,score_eq_trace_fiber_sum F T k kT,
      mul_sum,←sum_add_distrib]
    apply sum_nonneg
    intro R _
    have h := fibers R
    unfold tiedPetalFrame at h
    rw [sum_add_distrib,←mul_sum] at h
    unfold score ordinaryBalance
    simpa only [sum_add_distrib,←mul_sum] using h
  by_contra! no
  have a : ∑ x∈G,score F x≤0 := sum_nonpos fun x xg => (no x (mem_insert_of_mem xg)).le
  have b : 0<(G.card:ℤ) := by exact_mod_cast card_pos.mpr gN
  have c := Int.mul_neg_of_pos_of_neg b (no k (mem_insert_self _ _))
  omega

/-- The tied-block and private-core conditions only need to be
checked on the generating system. -/
theorem generated_private_sunflower_tied_petals
    (H : Finset (Finset V)) (K G : Finset V) (k : V) (kK : k∈K)
    (gN : G.Nonempty) (kg : Disjoint K G)
    (P : V→Finset V) (covered : ∀ x∈G,x∈P x) (inside : ∀ x∈G,P x⊆G)
    (petal : ∀ x∈G,K∪P x∈H)
    (tied : ∀ A∈H,∀ x∈G, (x∈A → P x⊆A) ∧ (x∉A → Disjoint A (P x)))
    (privacy : ∀ A∈H,(A∩K).Nonempty→∃ x∈G,A=K∪P x) :
    ∃ x∈insert k G,0≤score (generatedFamily H) x := by
  refine cardinalityWeighted_sunflower_tied_petals (generatedFamily H) K G k kK
    gN kg P covered inside (fun x xG => generatedFamily_contains (petal x xG))
    ?_ (generatedFamily_closed H) ?_
  · intro A a x xG
    obtain ⟨S,sub,rfl⟩ := mem_generatedFamily.mp a
    constructor
    · intro hit
      obtain ⟨B,b,xb⟩ := mem_biUnion.mp hit
      exact fun y yp => mem_biUnion.mpr ⟨B,b,(tied B (sub b) x xG).1 xb yp⟩
    · intro nx
      apply disjoint_left.mpr
      intro y sy yp
      obtain ⟨B,b,yb⟩ := mem_biUnion.mp sy
      have nxb : x∉B := fun xb => nx (mem_biUnion.mpr ⟨B,b,xb⟩)
      exact disjoint_left.mp ((tied B (sub b) x xG).2 nxb) yb yp
  · intro A a h
    obtain ⟨S,sub,rfl⟩ := mem_generatedFamily.mp a
    obtain ⟨v,hv⟩ := h
    obtain ⟨sv,vk⟩ := mem_inter.mp hv
    obtain ⟨B,b,vb⟩ := mem_biUnion.mp sv
    obtain ⟨x,xG,rfl⟩ := privacy B (sub b) ⟨v,mem_inter.mpr ⟨vb,vk⟩⟩
    exact ⟨fun z zk => mem_biUnion.mpr ⟨_,b,mem_union_left _ zk⟩,
      ⟨x,mem_inter.mpr ⟨mem_biUnion.mpr ⟨_,b,mem_union_right _ (covered x xG)⟩,xG⟩⟩⟩

#print axioms cardinalityWeighted_sunflower_tied_petals
#print axioms generated_private_sunflower_tied_petals
end UnionClosedBoundary
