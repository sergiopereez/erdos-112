/-
  Mejora local de la cota de densidad a partir de los cortes de grado mínimo.
-/
import Veintiuno

namespace K63.Puro

open Finset OGraph
open scoped Classical

variable {V : Type} (D : OGraph V)

private theorem local13 {U : Finset V} (ht : ¬ D.HasTT)
    (hn : D.NoIndepIn U 4) (hu : U.card = 13) (he : D.arcsIn U ≤ 32)
    (hmin : ∀ x ∈ U, 4 ≤ D.degIn U x) {v : V} (hv : v ∈ U)
    (hd : D.degIn U v = 4) :
    62 + D.degIn (U \ (U.filter fun x => D.degIn U x = 4)) v ≤ 2 * D.arcsIn U ∧
    ∀ x ∈ U, D.Adj x v → D.degIn U x ≤ 5 := by
  let A := D.outIn U v
  let B := D.inIn U v
  let X := D.nonIn U v
  obtain ⟨h1,h2,_,h4⟩ := local_bounds ht hn forces_3_9 hv
  change A.card ≤ 3 at h1
  change B.card ≤ 3 at h2
  change U.card = 1 + A.card + B.card + X.card at h4
  rw [D.degIn_eq] at hd
  change A.card + B.card = 4 at hd
  have h8 : X.card = 8 := by omega
  have hno : D.NoIndepIn X 3 := hn.nonIn hv
  have h32 := between_self_eq_32 ht hno h8
  rw [D.between_self] at h32
  obtain ⟨ha,hb⟩ := cost D hv ht
  change D.arcsIn U = D.arcsIn X + A.card + D.between A X + (∑ x ∈ B, D.degIn U x) at ha
  change D.arcsIn U = D.arcsIn X + B.card + D.between B X + (∑ x ∈ A, D.degIn U x) at hb
  have lo (S : Finset V) (hS : S ⊆ U) :
      4*S.card + (S.filter fun x => D.degIn U x ≠ 4).card ≤ ∑ x ∈ S, D.degIn U x := by
    have hh : ∑ x ∈ S, (4 + if D.degIn U x ≠ 4 then 1 else 0) ≤ ∑ x ∈ S, D.degIn U x :=
      Finset.sum_le_sum fun x hx => by have := hmin x (hS hx); split_ifs <;> omega
    rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_comm,
       ← Finset.card_filter] at hh
    exact hh
  have la := lo A (D.outIn_subset U v)
  have lb := lo B (D.inIn_subset U v)
  have cut (S : Finset V) (hS : S ⊆ U) (hi : D.IsIndep S) (hdis : Disjoint S X) :
      (S.card = 3 → 10 ≤ D.between S X) ∧ (S.card = 2 → 5 ≤ D.between S X) := by
    have hn' := hn.mono (Finset.union_subset hS (D.nonIn_subset U v))
    constructor
    · intro h
      have := lemma2 ht hi hdis (by rw [h]; exact hn')
      omega
    · intro h
      have := lemma2' ht forces_2_4 hi hdis (by rw [h]; exact hn')
      omega
  obtain ⟨a3,a2⟩ := cut A (D.outIn_subset U v) (isIndep_outIn ht _ _) (D.disjoint_outIn_nonIn U v)
  obtain ⟨b3,b2⟩ := cut B (D.inIn_subset U v) (isIndep_inIn ht _ _) (D.disjoint_inIn_nonIn U v)
  have hA : A.card = 2 := by omega
  have hB : B.card = 2 := by omega
  constructor
  · have hsub : D.nbIn (U \ (U.filter fun x => D.degIn U x = 4)) v ⊆
        (A.filter fun x => D.degIn U x ≠ 4) ∪ (B.filter fun x => D.degIn U x ≠ 4) := by
      intro x hx
      obtain ⟨hx',hxv⟩ := mem_nbIn.mp hx
      obtain ⟨hxU,hxL⟩ := Finset.mem_sdiff.mp hx'
      have hne : D.degIn U x ≠ 4 := fun h => hxL (Finset.mem_filter.mpr ⟨hxU,h⟩)
      rcases hxv with h | h
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_inIn.mpr ⟨hxU,h⟩,hne⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_outIn.mpr ⟨hxU,h⟩,hne⟩)
    have hhigh := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    change 62 + (D.nbIn (U \ (U.filter fun x => D.degIn U x = 4)) v).card ≤ 2 * D.arcsIn U
    omega
  · intro x hx h
    have aux (S : Finset V) (hS : S ⊆ U) (hs : S.card = 2) (hxS : x ∈ S)
        (hsum : ∑ y ∈ S, D.degIn U y ≤ 9) : D.degIn U x ≤ 5 := by
      have hh := Finset.card_nsmul_le_sum (S.erase x) (D.degIn U) 4
        (fun y hy => hmin y (hS (Finset.mem_of_mem_erase hy)))
      rw [smul_eq_mul,card_erase_of_mem hxS,hs] at hh
      rw [← Finset.add_sum_erase S (D.degIn U) hxS] at hsum
      change 1 * 4 ≤ ∑ y ∈ S.erase x, D.degIn U y at hh
      omega
    rcases h with h | h
    · exact aux B (D.inIn_subset U v) hB (mem_inIn.mpr ⟨hx,h⟩) (by omega)
    · exact aux A (D.outIn_subset U v) hA (mem_outIn.mpr ⟨hx,h⟩) (by omega)

/-- Tres vértices de grado cuatro formarían un triángulo. Los seis contactos
de ese triángulo con el resto son distintos y agotan el vecindario de cada
vértice de grado seis. -/
private theorem last13 {U L H J : Finset V} (ht : ¬ D.HasTT)
    (hn : D.NoIndepIn U 4) (hu : U.card = 13)
    (lu : L ⊆ U) (hH : H = U \ L) (ju : J ⊆ U)
    (dl : ∀ v ∈ L, D.degIn U v = 4) (dj : ∀ v ∈ J, D.degIn U v = 6)
    (hnbr : ∀ v ∈ L, ∀ y ∈ U, D.Adj y v → D.degIn U y ≤ 5)
    (two : ∀ v ∈ L, D.degIn H v ≤ 2)
    (hl : L.card = 3) (hj : 2 ≤ J.card) : False := by
  have huH : H ⊆ U := hH ▸ Finset.sdiff_subset
  have eq (v : V) (hv : v ∈ L) :
      insert v (D.nbIn U v) = L ∪ D.nbIn H v ∧ D.degIn H v = 2 := by
    have hsub : insert v (D.nbIn U v) ⊆ L ∪ D.nbIn H v := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Finset.mem_union_left _ hv
      obtain ⟨hyU,hyv⟩ := mem_nbIn.mp hy
      by_cases hyL : y ∈ L
      · exact Finset.mem_union_left _ hyL
      · exact Finset.mem_union_right _ (mem_nbIn.mpr ⟨by rw [hH]; exact mem_sdiff.mpr ⟨hyU,hyL⟩,hyv⟩)
    have hno : v ∉ D.nbIn U v := fun h => D.not_adj_self v (mem_nbIn.mp h).2
    have h1 := card_le_card hsub
    have h2 := card_union_le L (D.nbIn H v)
    have h3 := dl v hv
    have h4 := two v hv
    unfold degIn at h3 h4 ⊢
    rw [card_insert_of_notMem hno] at h1
    exact ⟨Finset.eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem hno]; omega),by omega⟩
  have adj (x : V) (hx : x ∈ L) (y : V) (hy : y ∈ L) (hne : x ≠ y) : D.Adj x y := by
    have hh : x ∈ insert y (D.nbIn U y) := (eq y hy).1.symm ▸ mem_union_left _ hx
    exact (mem_nbIn.mp ((mem_insert.mp hh).resolve_left hne)).2
  have reg (v : V) (hv : v ∈ L) (x : V) (hx : x ∈ D.nonIn U v) :
      D.degIn (D.nonIn U v) x = 4 := by
    apply degIn_eq_four ht (hn.nonIn (lu hv)) _ hx
    have h1 := D.card_eq_of_mem (lu hv)
    have h2 := dl v hv
    rw [D.degIn_eq] at h2
    omega
  have one (x : V) (hx : x ∈ H) : D.degIn L x ≤ 1 := by
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ :=
      Finset.two_lt_card_iff.mp (show 2 < L.card by omega)
    have hm : ∃ v ∈ L, ¬ D.Adj x v := by
      by_contra! h
      exact ht (D.hasTT_of_four (h a ha) (h b hb) (h c hc) (adj a ha b hb hab)
        (adj a ha c hc hac) (adj b hb c hc hbc))
    obtain ⟨v,hv,hm⟩ := hm
    have hxl : x ∉ L := (mem_sdiff.mp (show x ∈ U \ L from hH ▸ hx)).2
    have hxn : x ∈ D.nonIn U v :=
      mem_nonIn.mpr ⟨huH hx,fun h => hxl (h.symm ▸ hv),hm⟩
    have hdis : Disjoint (D.nbIn L x) (D.nbIn (D.nonIn U v) x) := by
      refine Finset.disjoint_left.mpr fun w hw hw' => ?_
      obtain ⟨_,hne,hna⟩ := mem_nonIn.mp (mem_nbIn.mp hw').1
      exact hna (adj w (mem_nbIn.mp hw).1 v hv hne)
    have hsub : D.nbIn L x ∪ D.nbIn (D.nonIn U v) x ⊆ D.nbIn U x := by
      intro y hy
      rcases mem_union.mp hy with h | h
      · exact mem_nbIn.mpr ⟨lu (mem_nbIn.mp h).1,(mem_nbIn.mp h).2⟩
      · exact mem_nbIn.mpr ⟨D.nonIn_subset U v (mem_nbIn.mp h).1,(mem_nbIn.mp h).2⟩
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint hdis] at hcard
    change D.degIn L x + D.degIn (D.nonIn U v) x ≤ D.degIn U x at hcard
    have h4 := reg v hv x hxn
    by_cases hz : 0 < D.degIn L x
    · obtain ⟨y,hy⟩ := Finset.card_pos.mp hz
      have := hnbr y (mem_nbIn.mp hy).1 x (huH hx) ((D.adj_comm _ _).mp (mem_nbIn.mp hy).2)
      omega
    · omega
  let C := H.filter fun x => 0 < D.degIn L x
  have six : 6 ≤ C.card := by
    have htot : D.between H L = 6 := by
      unfold between
      rw [sum_congr rfl fun v hv => (eq v hv).2, sum_const, smul_eq_mul, hl]
    rw [symm] at htot
    have hc : D.between L H ≤ C.card := by
      have h := Finset.sum_le_sum (s := H) (f := D.degIn L)
        (g := fun x => if 0 < D.degIn L x then 1 else 0)
        (fun x hx => by have := one x hx; split_ifs <;> omega)
      rw [← Finset.card_filter] at h
      exact h
    omega
  have jeq (y : V) (hy : y ∈ J) : D.nbIn U y = C := by
    have away (v : V) (hv : v ∈ L) : ¬ D.Adj v y := by
      intro h
      have := hnbr v hv y (ju hy) ((D.adj_comm _ _).mp h)
      have := dj y hy
      omega
    have hsub : C ⊆ D.nbIn U y := by
      intro x hx
      obtain ⟨hxH,hxL⟩ := mem_filter.mp hx
      obtain ⟨v,hv⟩ := Finset.card_pos.mp hxL
      obtain ⟨hvL,hvx⟩ := mem_nbIn.mp hv
      have hyv : y ∈ D.nonIn U v := by
        refine mem_nonIn.mpr ⟨ju hy,?_,fun h => away v hvL ((D.adj_comm _ _).mp h)⟩
        intro h
        have h1 := dj y hy
        have h2 := dl v hvL
        rw [h] at h1
        omega
      have hpart : D.nbIn U y ⊆ D.nbIn (D.nonIn U v) y ∪ D.nbIn H v := by
        intro z hz
        obtain ⟨hzU,hzy⟩ := mem_nbIn.mp hz
        have hzL : z ∉ L := fun h => away z h hzy
        by_cases hzv : D.Adj z v
        · exact mem_union_right _ (mem_nbIn.mpr
            ⟨by rw [hH]; exact mem_sdiff.mpr ⟨hzU,hzL⟩,hzv⟩)
        · exact mem_union_left _ (mem_nbIn.mpr ⟨mem_nonIn.mpr
            ⟨hzU,fun h => hzL (h.symm ▸ hvL), hzv⟩,hzy⟩)
      have hu' := card_union_le (D.nbIn (D.nonIn U v) y) (D.nbIn H v)
      have h6 := dj y hy
      have h4 := reg v hvL y hyv
      have h2 := two v hvL
      unfold degIn at h6 h4 h2
      have heq := Finset.eq_of_subset_of_card_le hpart (by omega)
      rw [heq]
      exact mem_union_right _ (mem_nbIn.mpr ⟨hxH,(D.adj_comm _ _).mp hvx⟩)
    have h6 := dj y hy
    unfold degIn at h6
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1 < J.card by omega)
  let X := D.nonIn U x
  have hyX : y ∈ X := by
    refine mem_nonIn.mpr ⟨ju hy,Ne.symm hxy,fun h => ?_⟩
    have hh : y ∈ D.nbIn U x := mem_nbIn.mpr ⟨ju hy,h⟩
    rw [jeq x hx,← jeq y hy] at hh
    exact D.not_adj_self y (mem_nbIn.mp hh).2
  have hX : X.card = 6 := by
    have h1 := D.card_eq_of_mem (ju hx)
    have h2 := dj x hx
    rw [D.degIn_eq] at h2
    unfold X
    omega
  have h0 : D.degIn X y = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hzX,hzy⟩ := mem_nbIn.mp hz
    have hz' : z ∈ D.nbIn U y := mem_nbIn.mpr ⟨(mem_nonIn.mp hzX).1,hzy⟩
    rw [jeq y hy,←jeq x hx] at hz'
    exact (mem_nonIn.mp hzX).2.2 (mem_nbIn.mp hz').2
  have h2 := ((hn.nonIn (ju hx)).nonIn hyX).card_lt_of_forces ht forces_2_4
  have hh := D.card_eq_of_mem hyX
  rw [D.degIn_eq] at h0
  change (D.nonIn X y).card < 4 at h2
  omega

/-- En trece vértices sin cuatro independientes ni un triángulo transitivo,
hay al menos treinta y tres arcos. -/
theorem density13 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 4)
    (hu : U.card = 13) : 33 ≤ D.arcsIn U := by
  by_contra! h
  have he : D.arcsIn U ≤ 32 := by omega
  let L := U.filter fun x => D.degIn U x = 4
  let H := U \ L
  let J := H.filter fun x => D.degIn U x = 6
  have lu : L ⊆ U := filter_subset _ _
  have jh : J ⊆ H := filter_subset _ _
  have ju : J ⊆ U := jh.trans Finset.sdiff_subset
  have bound (x : V) (hx : x ∈ U) : 4 ≤ D.degIn U x ∧ D.degIn U x ≤ 6 := by
    obtain ⟨h1,h2,h3,h4⟩ := local_bounds ht hn forces_3_9 hx
    rw [D.degIn_eq]
    omega
  have dl (x : V) (hx : x ∈ L) : D.degIn U x = 4 := (mem_filter.mp hx).2
  have dj (x : V) (hx : x ∈ J) : D.degIn U x = 6 := (mem_filter.mp hx).2
  have card : H.card + L.card = 13 := (Finset.card_sdiff_add_card_eq_card lu).trans hu
  have sum : H.card * 5 + J.card + L.card * 4 = 2 * D.arcsIn U := by
    have dh (x : V) (hx : x ∈ H) : D.degIn U x = 5 + if D.degIn U x = 6 then 1 else 0 := by
      obtain ⟨hxU,hxL⟩ := mem_sdiff.mp hx
      have hne : D.degIn U x ≠ 4 := fun h => hxL (mem_filter.mpr ⟨hxU,h⟩)
      have := bound x hxU
      split_ifs <;> omega
    have hsum : (∑ x ∈ H, D.degIn U x) + (∑ x ∈ L, D.degIn U x) =
        2*D.arcsIn U := (Finset.sum_sdiff (f := D.degIn U) lu).trans (D.between_self U)
    rw [sum_congr rfl dh, sum_add_distrib, ← card_filter,
      sum_congr rfl dl, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hsum
    exact hsum
  have hpos : 0 < L.card := by omega
  have lh (v : V) (hv : v ∈ L) : 62 + D.degIn H v ≤ 2 * D.arcsIn U ∧
      ∀ x ∈ U, D.Adj x v → D.degIn U x ≤ 5 :=
    local13 D ht hn hu he (fun x hx => (bound x hx).1) (lu hv) (dl v hv)
  have two (v : V) (hv : v ∈ L) : D.degIn H v ≤ 2 := by
    have := (lh v hv).1
    omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hpos
  have minL : 5 ≤ L.card + D.degIn H v := by
    have hsub : insert v (D.nbIn U v) ⊆ L ∪ D.nbIn H v := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact mem_union_left _ hv
      obtain ⟨hyU,hyv⟩ := mem_nbIn.mp hy
      by_cases hyL : y ∈ L
      · exact mem_union_left _ hyL
      · exact mem_union_right _ (mem_nbIn.mpr ⟨mem_sdiff.mpr ⟨hyU,hyL⟩,hyv⟩)
    have hno : v ∉ D.nbIn U v := fun h => D.not_adj_self v (mem_nbIn.mp h).2
    have hh := le_trans (card_le_card hsub) (card_union_le _ _)
    rw [card_insert_of_notMem hno] at hh
    have h4 := dl v hv
    unfold degIn at h4 ⊢
    omega
  have hvh := (lh v hv).1
  have hcard := card_le_card jh
  by_cases h31 : D.arcsIn U ≤ 31
  · have zero (x : V) (hx : x ∈ L) : D.degIn H x ≤ 0 := by
      have := (lh x hx).1
      omega
    exact bloc D ht hn L lu (by decide : 2+2=4) forces_2_4 forces_2_4 (by omega)
      (by change 4+2*0 ≤ H.card; omega) zero
  by_cases h3 : L.card ≤ 3
  · exact last13 D ht hn hu lu (show H = U \ L from rfl) ju dl dj (fun x hx => (lh x hx).2)
      two (by omega) (by omega)
  by_cases h5 : L.card ≤ 5
  · exact bloc D ht hn L lu (by decide : 2+2=4) forces_2_4 forces_2_4 (by omega)
      (by change 4+2*2 ≤ H.card; omega) two
  have sub : L ∪ J ⊆ U := union_subset lu ju
  have hJL : J ⊆ (L ∪ J) \ L := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_union_right _ hx,(mem_sdiff.mp (jh hx)).2⟩
  have hjcard := card_le_card hJL
  have zero (x : V) (hx : x ∈ L) : D.degIn ((L ∪ J) \ L) x ≤ 0 := by
    refine le_of_eq (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y hy => ?_))
    obtain ⟨hy',hyx⟩ := mem_nbIn.mp hy
    obtain ⟨hyU,hyL⟩ := mem_sdiff.mp hy'
    have hyJ := (mem_union.mp hyU).resolve_left hyL
    have h1 := (lh x hx).2 y (ju hyJ) hyx
    have h2 := dj y hyJ
    omega
  exact bloc D ht (hn.mono sub) L subset_union_left (by decide : 2+2=4)
    forces_2_4 forces_2_4 (by omega) (by omega) zero

end K63.Puro

#print axioms K63.Puro.density13
