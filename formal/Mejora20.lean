import Mejora21

/-!
En orden 20 el único caso que no se descarta con los cortes y el lema
de los dos bloques tiene once vértices de grado seis. En él las ternas
independientes obligan a que cada contacto con el otro bloque sea distinto.
-/

namespace K63.Puro
open Finset OGraph
open scoped Classical

variable {V : Type} (D : OGraph V)

/-- Las tres vecindades de una terna independiente han de cubrir al
menos seis de los nueve vértices del otro bloque. -/
private theorem cover20 {U L H : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (lu : L ⊆ U) (hu : H ⊆ U) (dis : Disjoint L H) (h9 : H.card = 9)
    {x y z : V} (hx : x ∈ L) (hy : y ∈ D.nonIn L x)
    (hz : z ∈ D.nonIn (D.nonIn L x) y) :
    6 ≤ (D.nbIn H x ∪ D.nbIn H y ∪ D.nbIn H z).card := by
  let W := D.nbIn H x ∪ D.nbIn H y ∪ D.nbIn H z
  have hxy : y ∈ D.nonIn U x := by
    obtain ⟨hl,he,ha⟩ := mem_nonIn.mp hy
    exact mem_nonIn.mpr ⟨lu hl,he,ha⟩
  have hxyz : z ∈ D.nonIn (D.nonIn U x) y := by
    obtain ⟨hz',he,ha⟩ := mem_nonIn.mp hz
    obtain ⟨hl,he',ha'⟩ := mem_nonIn.mp hz'
    exact mem_nonIn.mpr ⟨mem_nonIn.mpr ⟨lu hl,he',ha'⟩,he,ha⟩
  have h2 := ((hn.nonIn (lu hx)).nonIn hxy).nonIn hxyz
  have sub : H \ W ⊆ D.nonIn (D.nonIn (D.nonIn U x) y) z := by
    intro w hw
    obtain ⟨hwH,hwW⟩ := mem_sdiff.mp hw
    have ne (v : V) (hv : v ∈ L) : w ≠ v :=
      fun h => Finset.disjoint_left.mp dis hv (h ▸ hwH)
    refine mem_nonIn.mpr ⟨mem_nonIn.mpr ⟨mem_nonIn.mpr ⟨hu hwH,ne x hx,?_⟩,
      ne y (mem_nonIn.mp hy).1,?_⟩,ne z (mem_nonIn.mp (mem_nonIn.mp hz).1).1,?_⟩
    · exact fun h => hwW (mem_union_left _ (mem_union_left _ (mem_nbIn.mpr ⟨hwH,h⟩)))
    · exact fun h => hwW (mem_union_left _ (mem_union_right _ (mem_nbIn.mpr ⟨hwH,h⟩)))
    · exact fun h => hwW (mem_union_right _ (mem_nbIn.mpr ⟨hwH,h⟩))
  have bound := (h2.mono sub).card_lt_of_forces ht forces_2_4
  have hh := Finset.le_card_sdiff W H
  change 6 ≤ W.card
  omega

/-- Cada vértice de L pertenece a una terna independiente. Cada pareja
no adyacente de L también pertenece a una de esas ternas. -/
private theorem eleven20 {U L H : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (lu : L ⊆ U) (hH : H = U \ L) (h9 : H.card = 9) (h11 : L.card = 11)
    (dl : ∀ x ∈ L, D.degIn U x = 6)
    (two : ∀ x ∈ L, D.degIn H x ≤ 2) : False := by
  have hu : H ⊆ U := hH ▸ Finset.sdiff_subset
  have dis : Disjoint L H := by
    rw [hH]
    exact Finset.disjoint_left.mpr fun x hx hxH => (mem_sdiff.mp hxH).2 hx
  have part (x : V) (hx : x ∈ L) : D.degIn H x + D.degIn L x = 6 := by
    rw [hH, ← dl x hx]
    simp only [degIn, nbIn, card_filter]
    exact Finset.sum_sdiff lu
  have sizes (x : V) (hx : x ∈ L) : (D.nonIn L x).card + D.degIn L x = 10 := by
    have := D.card_eq_of_mem hx
    rw [D.degIn_eq]
    omega
  have exact2 (x : V) (hx : x ∈ L) : D.degIn H x = 2 := by
    have hs : 4 ≤ (D.nonIn L x).card := by
      have := sizes x hx
      have := part x hx
      omega
    obtain ⟨P,hP,hp,hi⟩ := (forces_2_4.exists_of_card_le D hs).resolve_left ht
    obtain ⟨y,hy,z,hz,hne⟩ := one_lt_card.mp (show 1 < P.card by omega)
    have hz' : z ∈ D.nonIn (D.nonIn L x) y :=
      mem_nonIn.mpr ⟨hP hz,hne.symm,fun h => h.elim (hi z hz y hy) (hi y hy z hz)⟩
    have bound := cover20 D ht hn lu hu dis h9 hx (hP hy) hz'
    have h1 := card_union_le (D.nbIn H x) (D.nbIn H y)
    have h2 := card_union_le (D.nbIn H x ∪ D.nbIn H y) (D.nbIn H z)
    have tx := two x hx
    have ty := two y (mem_nonIn.mp (hP hy)).1
    have tz := two z (mem_nonIn.mp (hP hz)).1
    unfold degIn at tx ty tz ⊢
    omega
  have inside (x : V) (hx : x ∈ L) : D.degIn L x = 4 := by
    have := part x hx
    have := exact2 x hx
    omega
  have meet (w : V) (hw : w ∈ H) (x : V) (hx : x ∈ D.nbIn L w)
      (y : V) (hy : y ∈ D.nbIn L w) (hne : x ≠ y) : D.Adj x y := by
    by_contra hr
    obtain ⟨hxL,hxw⟩ := mem_nbIn.mp hx
    obtain ⟨hyL,hyw⟩ := mem_nbIn.mp hy
    have hy' : y ∈ D.nonIn L x :=
      mem_nonIn.mpr ⟨hyL,hne.symm,fun h => hr ((D.adj_comm _ _).mp h)⟩
    have he := D.card_eq_of_mem hy'
    rw [add_assoc 1,← D.degIn_eq] at he
    have hdeg : D.degIn (D.nonIn L x) y ≤ D.degIn L y :=
      card_le_card (filter_subset_filter _ (D.nonIn_subset L x))
    have hpos : 0 < (D.nonIn (D.nonIn L x) y).card := by
      have := sizes x hxL
      have := inside x hxL
      have := inside y hyL
      omega
    obtain ⟨z,hz⟩ := card_pos.mp hpos
    have bound := cover20 D ht hn lu hu dis h9 hxL hy' hz
    have iw : w ∈ D.nbIn H x ∩ D.nbIn H y := mem_inter.mpr
      ⟨mem_nbIn.mpr ⟨hw,(D.adj_comm _ _).mp hxw⟩,mem_nbIn.mpr ⟨hw,(D.adj_comm _ _).mp hyw⟩⟩
    have h1 := card_pos.mpr (show (D.nbIn H x ∩ D.nbIn H y).Nonempty from ⟨w,iw⟩)
    have h2 := card_union_add_card_inter (D.nbIn H x) (D.nbIn H y)
    have h3 := card_union_le (D.nbIn H x ∪ D.nbIn H y) (D.nbIn H z)
    have tx := two x hxL
    have ty := two y hyL
    have tz := two z (mem_nonIn.mp (mem_nonIn.mp hz).1).1
    unfold degIn at tx ty tz
    omega
  have cap (w : V) (hw : w ∈ H) : D.degIn L w ≤ 2 := by
    by_contra! h
    obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card_iff.mp h
    exact ht (D.hasTT_of_four ((D.adj_comm _ _).mp (mem_nbIn.mp hx).2)
      ((D.adj_comm _ _).mp (mem_nbIn.mp hy).2) ((D.adj_comm _ _).mp (mem_nbIn.mp hz).2)
      (meet w hw x hx y hy hxy) (meet w hw x hx z hz hxz) (meet w hw y hy z hz hyz))
  have line : D.between H L = 22 := by
    unfold between
    rw [sum_congr rfl exact2,sum_const,smul_eq_mul,h11]
  have low : D.between L H ≤ H.card • 2 := Finset.sum_le_card_nsmul _ _ _ cap
  rw [symm,line,h9,smul_eq_mul] at low
  omega

/-- Veinte vértices sin cinco independientes ni un triángulo transitivo
inducen al menos sesenta y seis arcos. -/
theorem mejora20 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (hu : U.card = 20) : 66 ≤ D.arcsIn U := by
  by_contra! h
  have he : D.arcsIn U ≤ 65 := by omega
  have bound (x : V) (hx : x ∈ U) : 5 ≤ D.degIn U x ∧ D.degIn U x ≤ 8 := by
    obtain ⟨h1,h2,h3,h4⟩ := local_bounds ht hn forces_4_15 hx
    rw [D.degIn_eq]
    omega
  have hmin (x : V) (hx : x ∈ U) : 6 ≤ D.degIn U x := by
    have := bound x hx
    by_contra! h5
    have hmin' : ∀ y ∈ U, D.degIn U x ≤ D.degIn U y :=
      fun y hy => by have := bound y hy; omega
    have := oddSmall5 D ht hn hx hmin' (L:=66) (Or.inl ⟨hu, by omega, rfl⟩)
    omega
  let L := U.filter fun x => D.degIn U x = 6
  let H := U \ L
  let J := H.filter fun x => D.degIn U x = 8
  have lu : L ⊆ U := filter_subset _ _
  have jh : J ⊆ H := filter_subset _ _
  have ju : J ⊆ U := jh.trans Finset.sdiff_subset
  have dl (x : V) (hx : x ∈ L) : D.degIn U x = 6 := (mem_filter.mp hx).2
  have dj (x : V) (hx : x ∈ J) : D.degIn U x = 8 := (mem_filter.mp hx).2
  have card : H.card + L.card = 20 := (Finset.card_sdiff_add_card_eq_card lu).trans hu
  have sum : H.card * 7 + J.card + L.card * 6 = 2 * D.arcsIn U := by
    have dh (x : V) (hx : x ∈ H) : D.degIn U x = 7 + if D.degIn U x = 8 then 1 else 0 := by
      obtain ⟨hxU,hxL⟩ := mem_sdiff.mp hx
      have hne : D.degIn U x ≠ 6 := fun h => hxL (mem_filter.mpr ⟨hxU,h⟩)
      have := bound x hxU
      have := hmin x hxU
      split_ifs <;> omega
    have hsum : (∑ x ∈ H, D.degIn U x) + (∑ x ∈ L, D.degIn U x) =
        2*D.arcsIn U := (Finset.sum_sdiff (f := D.degIn U) lu).trans (D.between_self U)
    rw [sum_congr rfl dh, sum_add_distrib, ← card_filter,
      sum_congr rfl dl, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hsum
    exact hsum
  have low (v : V) (hv : v ∈ L) : 128 + D.degIn H v ≤ 2 * D.arcsIn U ∧
      ∀ x ∈ U, D.Adj x v → D.degIn U x ≤ 7 :=
    lowSmall5 D ht hn (L:=64) (Or.inl ⟨hu,rfl⟩) he hmin (lu hv) (dl v hv)
  have two (v : V) (hv : v ∈ L) : D.degIn H v ≤ 2 := by
    have := (low v hv).1
    omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < L.card by omega)
  have hvh := (low v hv).1
  have size := card_le_card jh
  by_cases h64 : D.arcsIn U ≤ 64
  · have zero (x : V) (hx : x ∈ L) : D.degIn H x ≤ 0 := by
      have := (low x hx).1
      omega
    exact bloc D ht hn L lu (by decide : 3+2=5) forces_3_9 forces_2_4 (by omega)
      (by change 4+3*0 ≤ H.card; omega) zero
  by_cases h10 : L.card ≤ 10
  · exact bloc D ht hn L lu (by decide : 3+2=5) forces_3_9 forces_2_4 (by omega)
      (by change 4+3*2 ≤ H.card; omega) two
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < J.card by omega)
  have sub : insert w (D.nbIn U w) ⊆ H := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact jh hw
    obtain ⟨hxU,hxw⟩ := mem_nbIn.mp hx
    refine mem_sdiff.mpr ⟨hxU,fun hxL => ?_⟩
    have h7 := (low x hxL).2 w (ju hw) ((D.adj_comm _ _).mp hxw)
    have h8 := dj w hw
    omega
  have h9 := card_le_card sub
  have hno : w ∉ D.nbIn U w := fun h => D.not_adj_self w (mem_nbIn.mp h).2
  rw [card_insert_of_notMem hno] at h9
  have h8 : (D.nbIn U w).card = 8 := dj w hw
  exact eleven20 D ht hn lu (show H = U \ L from rfl) (by omega) (by omega) dl two

end K63.Puro

#print axioms K63.Puro.mejora20
