import Local20

namespace K63.Puro.Check20
open Finset OGraph
open scoped Classical
variable {V : Type} {D : OGraph V} {X S M : Finset V}

structure Slice (D : OGraph V) (X S : Finset V) : Prop where
  ht : ¬ D.HasTT
  hn : D.NoIndepIn (S ∪ X) 5
  nx : D.NoIndepIn X 4
  cx : X.card = 13
  cs : S.card = 3
  hd : Disjoint S X
  hi : D.IsIndep S
  cut : D.between S X = 10
  ins : ∀ s ∈ S, 2 ≤ (D.inIn X s).card

structure Core (D : OGraph V) (X S M : Finset V) : Prop extends Slice D X S where
  cm : M.card = 3
  mx : M ⊆ X
  miss : ∀ m ∈ M, ∀ s ∈ S, ¬ D.Adj s m
  cl : ∀ m ∈ M, ∀ n ∈ M, m ≠ n → D.Adj m n
  one : ∀ x ∈ X, x ∉ M → D.degIn S x = 1

private theorem joinIndep {A B : Finset V} (ha : D.IsIndep A) (hb : D.IsIndep B)
    (h : ∀ a ∈ A, ∀ b ∈ B, ¬ D.Adj a b) : D.IsIndep (A ∪ B) := by
  intro u hu v hv e
  rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
  · exact ha u hu v hv e
  · exact h u hu v hv (Or.inl e)
  · exact h v hv u hu (Or.inr e)
  · exact hb u hu v hv e

theorem Slice.core (P : Slice D X S) : ∃ M, Core D X S M := by
  let M := X.filter fun x => D.degIn S x = 0
  have mx : M ⊆ X := filter_subset _ _
  have miss (m : V) (hm : m ∈ M) (s : V) (hs : s ∈ S) (h : D.Adj s m) : False := by
    have pos : 0 < D.degIn S m := card_pos.mpr ⟨s,mem_nbIn.mpr ⟨hs,h⟩⟩
    exact (Nat.ne_of_gt pos) (mem_filter.mp hm).2
  have no : D.NoIndepIn M 2 := by
    intro W sub h2 hi
    have dis : Disjoint S W := P.hd.mono_right (sub.trans mx)
    exact P.hn (S ∪ W) (union_subset_union_right (sub.trans mx))
      (by rw [card_union_of_disjoint dis,P.cs,h2])
      (joinIndep P.hi hi (fun s hs w hw => miss w (sub hw) s hs))
  have small := no.card_lt_of_forces P.ht forces_2_4
  have low (x : V) (_hx : x ∈ X) :
      1 ≤ D.degIn S x + if D.degIn S x = 0 then 1 else 0 := by split_ifs <;> omega
  have k := sum_le_sum low
  have val : (∑ x ∈ X, (D.degIn S x + if D.degIn S x = 0 then 1 else 0)) = 10 + M.card := by
    rw [sum_add_distrib,←card_filter]
    exact congrArg (· + M.card) P.cut
  have eq : (∑ _x ∈ X, 1) = 13 := by rw [sum_const,P.cx,smul_eq_mul]
  rw [val,eq] at k
  refine ⟨M,P,by omega,mx,miss,?_,?_⟩
  · intro m hm n hn ne
    by_contra h
    apply no {m,n} (insert_subset hm (singleton_subset_iff.mpr hn)) (card_pair ne)
    have i : D.IsIndep {n} := by
      intro a ha b hb
      rw [mem_singleton] at ha hb
      subst a b
      exact D.irrefl _
    exact isIndep_insert i (by
      intro v hv
      rw [mem_singleton] at hv
      subst v
      exact fun k => h ((D.adj_comm _ _).mp k))
  · intro x hx nx
    have hx0 : D.degIn S x ≠ 0 := fun h => nx (mem_filter.mpr ⟨hx,h⟩)
    have hh := (sum_eq_sum_iff_of_le low).mp (by rw [val,eq]; omega) x hx
    simpa [hx0] using hh.symm

namespace Core
variable (P : Core D X S M)
include P

theorem cycle : ∃ a b c, Cycle D M a b c := by
  obtain ⟨a,b,c,ab,ac,bc,e⟩ := card_eq_three.mp P.cm
  have ma : a ∈ M := by rw [e]; simp
  have mb : b ∈ M := by rw [e]; simp
  have mc : c ∈ M := by rw [e]; simp
  have r := P.cl a ma b mb ab
  have s := P.cl a ma c mc ac
  have t := P.cl b mb c mc bc
  rcases r with r|r
  · exact ⟨a,b,c,e,r,t.resolve_right (fun k => P.ht (D.hasTT_of_in r k s)),
      s.resolve_left (fun k => P.ht (D.hasTT_of_out r k t))⟩
  · exact ⟨a,c,b,by rw [e,pair_comm b c],s.resolve_right
      (fun k => P.ht (D.hasTT_of_in r k t)),
      t.resolve_left (fun k => P.ht (D.hasTT_of_out r k s)),r⟩

private theorem no3 {s : V} (hs : s ∈ S) : D.NoIndepIn (M ∪ D.nbIn X s) 3 := by
  intro W sub h3 hi
  have wx : W ⊆ X := sub.trans (union_subset P.mx (filter_subset _ _))
  have dis := P.hd.mono (erase_subset s S) wx
  refine P.hn (S.erase s ∪ W) (union_subset_union (erase_subset s S) wx) ?_
    (joinIndep (P.hi.mono (erase_subset s S)) hi ?_)
  · rw [card_union_of_disjoint dis,card_erase_of_mem hs,P.cs,h3]
  intro a ha w hw h
  obtain ⟨ne,ha'⟩ := mem_erase.mp ha
  have nw : w ∉ M := fun hm => P.miss w hm a ha' h
  have hn := mem_nbIn.mp ((mem_union.mp (sub hw)).resolve_left nw)
  have hc : (D.nbIn S w).card = 1 := P.one w (wx hw) nw
  exact ne (card_le_one_iff.mp hc.le (mem_nbIn.mpr ⟨ha',h⟩)
    (mem_nbIn.mpr ⟨hs,(D.adj_comm _ _).mp hn.2⟩))

private theorem sideCap {s : V} (hs : s ∈ S) :
    (D.inIn X s).card = 2 ∧ (D.outIn X s).card ≤ 2 := by
  have hi := (P.no3 hs).card_lt (show D.inIn X s ⊆ M ∪ D.nbIn X s from
    fun _ h => mem_union_right _ (mem_nbIn.mpr ⟨(mem_inIn.mp h).1,Or.inl (mem_inIn.mp h).2⟩))
    (isIndep_inIn P.ht X s)
  have ho := (P.no3 hs).card_lt (show D.outIn X s ⊆ M ∪ D.nbIn X s from
    fun _ h => mem_union_right _ (mem_nbIn.mpr ⟨(mem_outIn.mp h).1,Or.inr (mem_outIn.mp h).2⟩))
    (isIndep_outIn P.ht X s)
  have := P.ins s hs
  omega

private theorem exactSide {m s : V} (hm : m ∈ M) (hs : s ∈ S) :
    (D.inIn (D.nonIn X m) s).card = 1 ∧ (D.outIn (D.nonIn X m) s).card = 1 := by
  let Y := D.nonIn X m
  have yx := D.nonIn_subset X m
  have small (a : V) (ha : a ∈ S) :
      (D.inIn Y a).card ≤ 1 ∧ (D.outIn Y a).card ≤ 1 := by
    let T := M ∪ D.nbIn X a
    have no := (P.no3 ha).nonIn (show m ∈ T from mem_union_left _ hm)
    have hsub {w : V} (hw : w ∈ Y) (hwa : D.Adj w a) : w ∈ D.nonIn T m :=
      mem_nonIn.mpr ⟨mem_union_right _ (mem_nbIn.mpr ⟨yx hw,hwa⟩),(mem_nonIn.mp hw).2⟩
    have hi := no.card_lt (show D.inIn Y a ⊆ D.nonIn T m from
      fun _ h => hsub (mem_inIn.mp h).1 (Or.inl (mem_inIn.mp h).2)) (isIndep_inIn P.ht _ _)
    have ho := no.card_lt (show D.outIn Y a ⊆ D.nonIn T m from
      fun _ h => hsub (mem_outIn.mp h).1 (Or.inr (mem_outIn.mp h).2)) (isIndep_outIn P.ht _ _)
    omega
  have cap (a : V) (ha : a ∈ S) : D.degIn Y a ≤ 2 := by
    rw [D.degIn_eq]
    have := small a ha
    omega
  have six : 6 ≤ Y.card := by
    obtain ⟨h1,h2,_,h3⟩ := local_bounds P.ht P.nx forces_3_9 (P.mx hm)
    rw [P.cx] at h3
    unfold Y
    omega
  have low : 6 ≤ D.between Y S := by
    have k (x : V) (hx : x ∈ Y) : D.degIn S x = 1 :=
      P.one x (yx hx) (fun h => (mem_nonIn.mp hx).2.2
        (P.cl x h m hm (mem_nonIn.mp hx).2.1))
    rw [symm]
    unfold between
    rw [sum_congr rfl k,sum_const,smul_eq_mul,mul_one]
    exact six
  have eq : ∑ x ∈ S, D.degIn Y x = ∑ _x ∈ S, 2 := by
    refine le_antisymm (sum_le_sum cap) ?_
    rw [sum_const,P.cs,smul_eq_mul]
    exact low
  have k := (sum_eq_sum_iff_of_le cap).mp eq s hs
  rw [D.degIn_eq] at k
  have h := small s hs
  change (D.inIn Y s).card = 1 ∧ (D.outIn Y s).card = 1
  omega

private theorem oneOut {s m : V} (hs : s ∈ S) (hm : m ∈ M) :
    ((D.outIn X s).filter fun w => ¬ D.Adj m w).card = 1 := by
  have eq : ((D.outIn X s).filter fun w => ¬ D.Adj m w) = D.outIn (D.nonIn X m) s := by
    ext w
    simp only [mem_filter,mem_outIn,mem_nonIn]
    constructor
    · rintro ⟨⟨wx,sw⟩,n⟩
      exact ⟨⟨wx,fun h => P.miss m hm s hs (Or.inl (h ▸ sw)),
        fun k => n ((D.adj_comm _ _).mp k)⟩,sw⟩
    · rintro ⟨⟨wx,_,n⟩,sw⟩
      exact ⟨⟨wx,sw⟩,fun k => n ((D.adj_comm _ _).mp k)⟩
  rw [eq]
  exact (P.exactSide hm hs).2

private theorem oneIn {s m : V} (hs : s ∈ S) (hm : m ∈ M) :
    ((D.inIn X s).filter fun w => ¬ D.Adj m w).card = 1 := by
  have eq : ((D.inIn X s).filter fun w => ¬ D.Adj m w) = D.inIn (D.nonIn X m) s := by
    ext w
    simp only [mem_filter,mem_inIn,mem_nonIn]
    constructor
    · rintro ⟨⟨wx,ws⟩,n⟩
      exact ⟨⟨wx,fun h => P.miss m hm s hs (Or.inr (h ▸ ws)),
        fun k => n ((D.adj_comm _ _).mp k)⟩,ws⟩
    · rintro ⟨⟨wx,_,n⟩,ws⟩
      exact ⟨⟨wx,ws⟩,fun k => n ((D.adj_comm _ _).mp k)⟩
  rw [eq]
  exact (P.exactSide hm hs).1

omit P in
private theorem makeDouble {T : Finset V} (tc : T.card = 2) (ti : D.IsIndep T)
    (miss : ∀ m ∈ M, (T.filter fun w => ¬ D.Adj m w).card = 1) : Double D M T := by
  refine ⟨tc,ti,?_⟩
  intro m hm
  let W := T.filter fun w => D.Adj m w
  have e := card_filter_add_card_filter_not (s:=T) (fun w => D.Adj m w)
  rw [miss m hm,tc] at e
  have k : W.card = 1 := by unfold W; omega
  obtain ⟨x,hx⟩ := card_eq_one.mp k
  refine ⟨x,mem_filter.mp (show x ∈ W by rw [hx]; simp),?_⟩
  intro y hy
  have yy : y ∈ W := mem_filter.mpr hy
  rwa [hx,mem_singleton] at yy

private theorem select :
    ∃ r ∈ S, ∃ p ∈ S, ∃ q ∈ S, S = {r,p,q} ∧ (D.outIn X r).card = 2 ∧
      (D.outIn X p).card = 1 ∧ (D.outIn X q).card = 1 := by
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < M.card by rw [P.cm]; decide)
  have size (s : V) (hs : s ∈ S) :
      1 ≤ (D.outIn X s).card ∧ (D.outIn X s).card ≤ 2 := by
    have d := P.oneOut hs hm
    exact ⟨d ▸ card_le_card (filter_subset _ _),(P.sideCap hs).2⟩
  have total : ∑ s ∈ S, (D.outIn X s).card = 4 := by
    have k := P.cut
    rw [symm] at k
    unfold between at k
    have deg (s : V) (hs : s ∈ S) : D.degIn X s = (D.outIn X s).card + 2 := by
      rw [D.degIn_eq,(P.sideCap hs).1]
    rw [sum_congr rfl deg,sum_add_distrib,sum_const,P.cs,smul_eq_mul] at k
    omega
  obtain ⟨r,hr,h2⟩ : ∃ r ∈ S, (D.outIn X r).card = 2 := by
    by_contra! h
    have k := sum_le_card_nsmul S (fun s => (D.outIn X s).card) 1 (fun s hs => by
      have := size s hs
      have := h s hs
      omega)
    rw [total,P.cs,smul_eq_mul] at k
    omega
  have e : (S.erase r).card = 2 := by rw [card_erase_of_mem hr,P.cs]
  obtain ⟨p,q,pq,ef⟩ := card_eq_two.mp e
  have hp := mem_of_mem_erase (show p ∈ S.erase r by rw [ef]; simp)
  have hq := mem_of_mem_erase (show q ∈ S.erase r by rw [ef]; simp)
  have ep := size p hp
  have eq := size q hq
  rw [←add_sum_erase S (fun s => (D.outIn X s).card) hr,ef,sum_pair pq] at total
  have s3 : S = {r,p,q} := by rw [← ef,insert_erase hr]
  exact ⟨r,hr,p,hp,q,hq,s3,h2,by omega,by omega⟩

private theorem required {s m x y : V} (hs : s ∈ S) (hm : m ∈ M)
    (hx : x ∈ D.outIn X s) (hy : y ∈ D.inIn X s)
    (nx : ¬ D.Adj m x) (ny : ¬ D.Adj m y) : D.arc x y := by
  obtain ⟨xx,sx⟩ := mem_outIn.mp hx
  obtain ⟨yx,ys⟩ := mem_inIn.mp hy
  have xm : x ≠ m := fun e => P.miss m hm s hs (Or.inl (e ▸ sx))
  have ym : y ≠ m := fun e => P.miss m hm s hs (Or.inr (e ▸ ys))
  have xy : x ≠ y := fun e => D.asymm _ _ sx (e.symm ▸ ys)
  let T := M ∪ D.nbIn X s
  have xt : x ∈ T := mem_union_right _ (mem_nbIn.mpr ⟨xx,Or.inr sx⟩)
  have yt : y ∈ T := mem_union_right _ (mem_nbIn.mpr ⟨yx,Or.inl ys⟩)
  by_contra h
  have ni : ¬ D.Adj x y := fun k => k.elim h (fun u => P.ht ⟨y,s,x,ys,sx,u⟩)
  have hi : D.IsIndep {m} := by
    intro a ha b hb
    rw [mem_singleton] at ha hb
    subst a b
    exact D.irrefl _
  have hx' : D.IsIndep {x,m} := isIndep_insert hi (by
    intro w hw
    rw [mem_singleton] at hw
    exact hw.symm ▸ nx)
  apply (P.no3 hs) {y,x,m} (insert_subset yt (insert_subset xt
    (singleton_subset_iff.mpr (mem_union_left _ hm))))
  · rw [card_insert_of_notMem,card_pair xm]
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨xy.symm,ym⟩
  · exact isIndep_insert hx' (by
      intro w hw
      rw [mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl
      · exact ni
      · exact ny)

private theorem single {s : V} (hs : s ∈ S) (k : (D.outIn X s).card = 1) :
    ∃ z, D.outIn X s = {z} ∧ (∀ m ∈ M, ¬ D.Adj m z) ∧
    ∀ x ∈ D.inIn X s, D.arc z x := by
  obtain ⟨z,ze⟩ := card_eq_one.mp k
  have zm (m : V) (hm : m ∈ M) : ¬ D.Adj m z := by
    have h := P.oneOut hs hm
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((D.outIn X s).filter
      fun w => ¬ D.Adj m w).card by omega)
    rw [mem_filter,ze,mem_singleton] at hw
    exact hw.1 ▸ hw.2
  refine ⟨z,ze,zm,?_⟩
  intro x hx
  obtain ⟨a,b,c,ab,ac,bc,e⟩ := card_eq_three.mp P.cm
  obtain ⟨m,hm,mx⟩ : ∃ m ∈ M, ¬ D.Adj m x := by
    by_contra! h
    have ma : a ∈ M := by rw [e]; simp
    have mb : b ∈ M := by rw [e]; simp
    have mc : c ∈ M := by rw [e]; simp
    exact P.ht (D.hasTT_of_four (P.cl a ma b mb ab) (P.cl a ma c mc ac) (h a ma)
      (P.cl b mb c mc bc) (h b mb) (h c mc))
  exact P.required hs hm (by rw [ze]; simp) hx (zm m hm) mx

private theorem cover {r p q : V} (hs : S = {r,p,q}) :
    X = M ∪ (D.outIn X p ∪ D.inIn X p) ∪ (D.outIn X q ∪ D.inIn X q) ∪
      D.outIn X r ∪ D.inIn X r := by
  apply Subset.antisymm
  · intro x hx
    by_cases hm : x ∈ M
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ hm)))
    obtain ⟨s,h⟩ := card_pos.mp (show 0 < (D.nbIn S x).card from
      show 0 < D.degIn S x by rw [P.one x hx hm]; decide)
    obtain ⟨hs',a⟩ := mem_nbIn.mp h
    rw [hs,mem_insert,mem_insert,mem_singleton] at hs'
    have hw : x ∈ D.outIn X s ∪ D.inIn X s := by
      exact a.elim (fun h => mem_union_left _ (mem_outIn.mpr ⟨hx,h⟩))
        (fun h => mem_union_right _ (mem_inIn.mpr ⟨hx,h⟩))
    rcases hs' with e|e|e
    · subst s
      rcases mem_union.mp hw with h | h
      · exact mem_union_left _ (mem_union_right _ h)
      · exact mem_union_right _ h
    · subst s
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hw)))
    · subst s
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ hw))
  · exact union_subset (union_subset (union_subset
      (union_subset P.mx (union_subset (D.outIn_subset _ _) (D.inIn_subset _ _)))
      (union_subset (D.outIn_subset _ _) (D.inIn_subset _ _))) (D.outIn_subset _ _))
      (D.inIn_subset _ _)

theorem finish : 34 ≤ D.arcsIn X := by
  obtain ⟨r,hr,p,hp,q,hq,hs,cr,cp,cq⟩ := P.select
  obtain ⟨z,ez,nz,az⟩ := P.single hp cp
  obtain ⟨w,ew,nw,bw⟩ := P.single hq cq
  have eq := P.cover hs
  rw [ez,ew,singleton_union,singleton_union] at eq
  have inc (s : V) (hs : s ∈ S) : Double D M (D.inIn X s) :=
    makeDouble (P.sideCap hs).1 (isIndep_inIn P.ht _ _) (fun _ hm => P.oneIn hs hm)
  have K : Case D X M (D.outIn X r) (D.inIn X r) (D.inIn X p) (D.inIn X q) z w := by
    refine ⟨P.ht,P.nx,P.cx,eq,makeDouble cr (isIndep_outIn P.ht _ _)
      (fun _ hm => P.oneOut hr hm),inc r hr,inc p hp,inc q hq,nz,nw,az,bw,?_,?_⟩
    · exact fun _ hu _ hy h => P.ht ⟨_,_,_,(mem_inIn.mp hy).2,(mem_outIn.mp hu).2,h⟩
    · exact fun _ hm _ hu _ hy => P.required hr hm hu hy
  obtain ⟨a,b,c,k⟩ := P.cycle
  exact K.finish k

end Core

theorem Slice.finish (P : Slice D X S) : 34 ≤ D.arcsIn X := by
  obtain ⟨M,K⟩ := P.core
  exact K.finish

/-- El lema de suma solo necesita dos entradas por cada vértice del lado S. -/
theorem sum44 (ht : ¬ D.HasTT) (hn : D.NoIndepIn (S ∪ X) 5)
    (nx : D.NoIndepIn X 4) (cx : X.card = 13) (cs : S.card = 3)
    (hd : Disjoint S X) (hi : D.IsIndep S)
    (ins : ∀ s ∈ S, 2 ≤ (D.inIn X s).card) :
    44 ≤ D.arcsIn X + D.between S X := by
  have den := density13 D X ht nx cx
  have cut := cut_near D ht hi hd (by rw [cs]; exact hn) (by rw [cs]; exact nx)
  by_contra! h
  have A : Slice D X S := ⟨ht,hn,nx,cx,cs,hd,hi,by omega,ins⟩
  have := A.finish
  omega

def flip (D : OGraph V) : OGraph V :=
  ⟨fun x y => D.arc y x,fun _ _ => D.asymm _ _⟩

private theorem flipNo {U : Finset V} {n : ℕ} (h : D.NoIndepIn U n) :
    (flip D).NoIndepIn U n :=
  fun W hw k hi => h W hw k (fun x hx y hy => hi y hy x hx)

private theorem flipIndep (h : D.IsIndep S) : (flip D).IsIndep S :=
  fun x hx y hy => h y hy x hx

theorem sum44' (ht : ¬ D.HasTT) (hn : D.NoIndepIn (S ∪ X) 5)
    (nx : D.NoIndepIn X 4) (cx : X.card = 13) (cs : S.card = 3)
    (hd : Disjoint S X) (hi : D.IsIndep S)
    (outs : ∀ s ∈ S, 2 ≤ (D.outIn X s).card) :
    44 ≤ D.arcsIn X + D.between S X := by
  have te : ¬ (flip D).HasTT := by
    rintro ⟨x,y,z,a,b,c⟩
    exact ht ⟨z,y,x,b,a,c⟩
  have inc : ∀ s ∈ S, 2 ≤ ((flip D).inIn X s).card := by
    intro s hs
    have eq : (flip D).inIn X s = D.outIn X s := by
      ext w
      simp only [mem_inIn,mem_outIn,flip]
    rw [eq]
    exact outs s hs
  have c := sum44 te (flipNo hn) (flipNo nx) cx cs hd (flipIndep hi) inc
  have e : (flip D).arcsIn X = D.arcsIn X := by
    rw [←(flip D).sum_card_outIn,←D.sum_card_inIn]
    refine sum_congr rfl fun x _ => congrArg card ?_
    ext w
    simp only [mem_outIn,mem_inIn,flip]
  have b : (flip D).between S X = D.between S X := by
    refine sum_congr rfl fun x _ => congrArg card ?_
    ext w
    simp only [mem_nbIn,Adj,flip,or_comm]
  rwa [e,b] at c

private theorem semi {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (hu : U.card = 20) (he : D.arcsIn U = 66) (v : V) (hv : v ∈ U) :
    3 ≤ (D.outIn U v).card ∧ 3 ≤ (D.inIn U v).card := by
  have min6 := Twenty.min6 D ht hn hu he
  obtain ⟨a,b,_,c⟩ := local_bounds ht hn forces_4_15 hv
  have d := min6 v hv
  rw [D.degIn_eq] at d
  have aux (S T : Finset V) (su : S ⊆ U) (tu : T ⊆ U)
      (si : D.IsIndep S) (sd : Disjoint S (D.nonIn U v))
      (s4 : S.card = 4) (t2 : T.card = 2) (cx : (D.nonIn U v).card = 13)
      (eq : D.arcsIn U = D.arcsIn (D.nonIn U v) + S.card +
        D.between S (D.nonIn U v) + (∑ x ∈ T, D.degIn U x)) : False := by
    have low := card_nsmul_le_sum T (fun x => D.degIn U x) 6 (fun x hx => min6 x (tu hx))
    rw [smul_eq_mul] at low
    have den := density13 D _ ht (hn.nonIn hv) cx
    have l := lemma2 ht si sd (by rw [s4]; exact hn.mono (union_subset su (D.nonIn_subset U v)))
    omega
  obtain ⟨qa,qb⟩ := cost D hv ht
  constructor
  · by_contra! h
    exact aux _ _ (D.inIn_subset U v) (D.outIn_subset U v) (isIndep_inIn ht _ _)
      (D.disjoint_inIn_nonIn U v) (by omega) (by omega) (by omega) qb
  · by_contra! h
    exact aux _ _ (D.outIn_subset U v) (D.inIn_subset U v) (isIndep_outIn ht _ _)
      (D.disjoint_outIn_nonIn U v) (by omega) (by omega) (by omega) qa

theorem cortes {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (hu : U.card = 20) : Cortes20 D U := by
  intro he v hv hd
  obtain ⟨a,b⟩ := semi ht hn hu he v hv
  have k := D.card_eq_of_mem hv
  rw [D.degIn_eq] at hd
  have cx : (D.nonIn U v).card = 13 := by omega
  constructor
  · apply sum44 ht (hn.mono (union_subset (D.outIn_subset U v) (D.nonIn_subset U v)))
      (hn.nonIn hv) cx (by omega) (D.disjoint_outIn_nonIn U v) (isIndep_outIn ht U v)
    intro s hs
    obtain ⟨su,vs⟩ := mem_outIn.mp hs
    have low := (semi ht hn hu he s su).2
    have sub : (D.inIn U s).erase v ⊆ D.inIn (D.nonIn U v) s := by
      intro y hy
      obtain ⟨ne,hys⟩ := mem_erase.mp hy
      obtain ⟨yu,ys⟩ := mem_inIn.mp hys
      exact mem_inIn.mpr ⟨mem_nonIn.mpr ⟨yu,ne,fun h => ht (D.hasTT_of_in ys vs h)⟩,ys⟩
    have card := card_le_card sub
    rw [card_erase_of_mem (mem_inIn.mpr ⟨hv,vs⟩)] at card
    omega
  · apply sum44' ht (hn.mono (union_subset (D.inIn_subset U v) (D.nonIn_subset U v)))
      (hn.nonIn hv) cx (by omega) (D.disjoint_inIn_nonIn U v) (isIndep_inIn ht U v)
    intro s hs
    obtain ⟨su,sv⟩ := mem_inIn.mp hs
    have low := (semi ht hn hu he s su).1
    have sub : (D.outIn U s).erase v ⊆ D.outIn (D.nonIn U v) s := by
      intro y hy
      obtain ⟨ne,hys⟩ := mem_erase.mp hy
      obtain ⟨yu,sy⟩ := mem_outIn.mp hys
      exact mem_outIn.mpr ⟨mem_nonIn.mpr ⟨yu,ne,fun h => ht (D.hasTT_of_out sy sv h)⟩,sy⟩
    have card := card_le_card sub
    rw [card_erase_of_mem (mem_outIn.mpr ⟨hv,sv⟩)] at card
    omega

end K63.Puro.Check20

namespace K63.Puro
open OGraph

/-- Los veinte vértices sin triángulo transitivo ni cinco independientes
inducen al menos sesenta y siete arcos. -/
theorem extra20 {V : Type} (D : OGraph V) (U : Finset V) (ht : ¬ D.HasTT)
    (hn : D.NoIndepIn U 5) (hu : U.card = 20) : 67 ≤ D.arcsIn U :=
  extra20_of_cortes D U ht hn hu (Check20.cortes ht hn hu)
end K63.Puro

#print axioms K63.Puro.extra20
