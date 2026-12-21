import Extra21

/-!
Reducción de la cota 67 al lema del corte de tres vértices.
La hipótesis local se demuestra por separado en Extra20.md.
-/

namespace K63.Puro
open Finset OGraph
open scoped Classical
variable {V : Type} (D : OGraph V)

def Cortes20 (U : Finset V) : Prop :=
  D.arcsIn U = 66 → ∀ v ∈ U, D.degIn U v = 6 →
    44 ≤ D.arcsIn (D.nonIn U v) + D.between (D.outIn U v) (D.nonIn U v) ∧
    44 ≤ D.arcsIn (D.nonIn U v) + D.between (D.inIn U v) (D.nonIn U v)

namespace Twenty

theorem min6 {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (hu : U.card = 20) (he : D.arcsIn U = 66) (v : V) (hv : v ∈ U) :
    6 ≤ D.degIn U v := by
  have min5 (x : V) (hx : x ∈ U) : 5 ≤ D.degIn U x := by
    obtain ⟨_,_,a,b⟩ := local_bounds ht hn forces_4_15 hx
    rw [D.degIn_eq]
    omega
  by_contra! h
  have hh := min5 v hv
  obtain ⟨a,b,_,c⟩ := local_bounds ht hn forces_4_15 hv
  have d := D.degIn_eq U v
  have h14 : (D.nonIn U v).card = 14 := by omega
  have den := mejora14 D _ ht (hn.nonIn hv) h14
  have aux (S T : Finset V) (su : S ⊆ U) (tu : T ⊆ U)
      (si : D.IsIndep S) (sd : Disjoint S (D.nonIn U v)) (s4 : S.card ≤ 4)
      (st : S.card + T.card = 5) (ge : T.card ≤ S.card)
      (eq : D.arcsIn U = D.arcsIn (D.nonIn U v) + S.card +
        D.between S (D.nonIn U v) + (∑ x ∈ T, D.degIn U x)) : False := by
    have low := card_nsmul_le_sum T (fun x => D.degIn U x) 5 (fun x hx => min5 x (tu hx))
    rw [smul_eq_mul] at low
    have n := hn.mono (union_subset su (D.nonIn_subset U v))
    by_cases k : S.card = 4
    · have l := lemma2 ht si sd (by rw [k]; exact n)
      omega
    · have k3 : S.card = 3 := by omega
      have l := cut_near D ht si sd (by rw [k3]; exact n) (by rw [k3]; exact hn.nonIn hv)
      omega
  obtain ⟨qa,qb⟩ := cost D hv ht
  rcases Nat.le_total (D.inIn U v).card (D.outIn U v).card with k | k
  · exact aux _ _ (D.outIn_subset U v) (D.inIn_subset U v) (isIndep_outIn ht _ _)
      (D.disjoint_outIn_nonIn U v) a (by omega) k qa
  · exact aux _ _ (D.inIn_subset U v) (D.outIn_subset U v) (isIndep_inIn ht _ _)
      (D.disjoint_inIn_nonIn U v) b (by omega) k qb

private structure Split (U L H : Finset V) : Prop where
  ht : ¬ D.HasTT
  hn : D.NoIndepIn U 5
  hu : U.card = 20
  he : D.arcsIn U = 66
  hl : L.card = 8
  hh : H.card = 12
  lu : L ⊆ U
  eqH : H = U \ L
  dl : ∀ x ∈ L, D.degIn U x = 6
  dh : ∀ x ∈ H, D.degIn U x = 7
  two : ∀ x ∈ L, D.degIn H x ≤ 2

namespace Split

variable {D} {U L H : Finset V} (P : Split D U L H)
include P

private theorem sub : H ⊆ U := by rw [P.eqH]; exact sdiff_subset

private theorem part {x : V} (hx : x ∈ L) :
    D.degIn H x + D.degIn L x = 6 := by
  rw [P.eqH, ← P.dl x hx]
  simp only [degIn, nbIn, card_filter]
  exact sum_sdiff P.lu

private theorem common {x y : V} (hx : x ∈ L) (hy : y ∈ D.nonIn L x) :
    (D.nbIn H x ∪ D.nbIn H y).card = 4 ∧
    D.NoIndepIn (H \ (D.nbIn H x ∪ D.nbIn H y)) 3 ∧
    (H \ (D.nbIn H x ∪ D.nbIn H y)).card = 8 := by
  let W := D.nbIn H x ∪ D.nbIn H y
  obtain ⟨hy',ne,hyx⟩ := mem_nonIn.mp hy
  have hys : y ∈ D.nonIn U x := mem_nonIn.mpr ⟨P.lu hy',ne,hyx⟩
  have no : D.NoIndepIn (H \ W) 3 := by
    apply ((P.hn.nonIn (P.lu hx)).nonIn hys).mono
    intro w hw
    obtain ⟨hwH,hwW⟩ := mem_sdiff.mp hw
    have nw : w ∉ L := (mem_sdiff.mp (show w ∈ U \ L by rw [←P.eqH]; exact hwH)).2
    exact mem_nonIn.mpr ⟨mem_nonIn.mpr ⟨P.sub hwH,fun e => nw (e.symm ▸ hx),
      fun h => hwW (mem_union_left _ (mem_nbIn.mpr ⟨hwH,h⟩))⟩,fun e => nw (e.symm ▸ hy'),
      fun h => hwW (mem_union_right _ (mem_nbIn.mpr ⟨hwH,h⟩))⟩
  have k := no.card_lt_of_forces P.ht forces_3_9
  have cap : W.card ≤ 4 := le_trans (card_union_le _ _) (Nat.add_le_add (P.two x hx) (P.two y hy'))
  have s : W ⊆ H := union_subset (filter_subset _ _) (filter_subset _ _)
  have he := (card_sdiff_add_card_eq_card s).trans P.hh
  exact ⟨by change W.card = 4; omega,no,by change (H \ W).card = 8; omega⟩

private theorem exact2 {x : V} (hx : x ∈ L) :
    D.degIn H x = 2 ∧ (D.nonIn L x).card = 3 := by
  have a := P.part hx
  have b := D.card_eq_of_mem hx
  rw [add_assoc 1,← D.degIn_eq,P.hl] at b
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (D.nonIn L x).card by omega)
  have c := (P.common hx hy).1
  have k := card_union_le (D.nbIn H x) (D.nbIn H y)
  have e := P.two x hx
  have f := P.two y (mem_nonIn.mp hy).1
  change (D.nbIn H x).card + D.degIn L x = 6 at a
  unfold degIn at e f
  change (D.nbIn H x).card = 2 ∧ _
  omega

private theorem meet {w x y : V} (hw : w ∈ H) (hx : x ∈ D.nbIn L w)
    (hy : y ∈ D.nbIn L w) (ne : x ≠ y) : D.Adj x y := by
  obtain ⟨hx',hxw⟩ := mem_nbIn.mp hx
  obtain ⟨hy',hyw⟩ := mem_nbIn.mp hy
  by_contra h
  have hyx : y ∈ D.nonIn L x := mem_nonIn.mpr ⟨hy',ne.symm,fun h' => h ((D.adj_comm _ _).mp h')⟩
  have c := (P.common hx' hyx).1
  have k := card_union_add_card_inter (D.nbIn H x) (D.nbIn H y)
  have e := P.two x hx'
  have f := P.two y hy'
  have hit : w ∈ D.nbIn H x ∩ D.nbIn H y := mem_inter.mpr
    ⟨mem_nbIn.mpr ⟨hw,(D.adj_comm _ _).mp hxw⟩,mem_nbIn.mpr ⟨hw,(D.adj_comm _ _).mp hyw⟩⟩
  have pos := card_pos.mpr (show (D.nbIn H x ∩ D.nbIn H y).Nonempty from ⟨w,hit⟩)
  unfold degIn at e f
  omega

private theorem cap {w : V} (hw : w ∈ H) : D.degIn L w ≤ 2 := by
  by_contra! h
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := two_lt_card_iff.mp h
  exact P.ht (D.hasTT_of_four ((D.adj_comm _ _).mp (mem_nbIn.mp hx).2)
    ((D.adj_comm _ _).mp (mem_nbIn.mp hy).2) ((D.adj_comm _ _).mp (mem_nbIn.mp hz).2)
    (P.meet hw hx hy hxy) (P.meet hw hx hz hxz) (P.meet hw hy hz hyz))

private theorem contact {w : V} (hw : w ∈ H) : ∃ x ∈ L, D.Adj x w := by
  by_contra! h
  have hv := P.sub hw
  obtain ⟨a,b,_,c⟩ := local_bounds P.ht P.hn forces_4_15 hv
  have d := P.dh w hw
  rw [D.degIn_eq] at d
  rw [P.hu] at c
  have h12 : (D.nonIn U w).card = 12 := by omega
  have den := mejora12 D _ P.ht (P.hn.nonIn hv) h12
  have aux (S T : Finset V) (su : S ⊆ U) (tu : T ⊆ D.nbIn U w)
      (si : D.IsIndep S) (sd : Disjoint S (D.nonIn U w))
      (s4 : S.card = 4) (t3 : T.card = 3)
      (eq : D.arcsIn U = D.arcsIn (D.nonIn U w) + S.card +
        D.between S (D.nonIn U w) + (∑ x ∈ T, D.degIn U x)) : False := by
    have k (x : V) (hx : x ∈ T) : D.degIn U x = 7 := by
      obtain ⟨hx',hxw⟩ := mem_nbIn.mp (tu hx)
      apply P.dh
      rw [P.eqH]
      exact mem_sdiff.mpr ⟨hx',fun hxL => h x hxL hxw⟩
    rw [sum_congr rfl k,sum_const,smul_eq_mul,s4,t3,P.he] at eq
    have cut := lemma2 P.ht si sd (by
      rw [s4]
      exact P.hn.mono (union_subset su (D.nonIn_subset U w)))
    omega
  obtain ⟨ca,cb⟩ := cost D hv P.ht
  by_cases k : (D.outIn U w).card = 4
  · exact aux _ (D.inIn U w) (D.outIn_subset U w)
      (fun _ hx => mem_nbIn.mpr ⟨(mem_inIn.mp hx).1,Or.inl (mem_inIn.mp hx).2⟩)
      (isIndep_outIn P.ht _ _) (D.disjoint_outIn_nonIn U w) k (by omega) ca
  · exact aux _ (D.outIn U w) (D.inIn_subset U w)
      (fun _ hx => mem_nbIn.mpr ⟨(mem_outIn.mp hx).1,Or.inr (mem_outIn.mp hx).2⟩)
      (isIndep_inIn P.ht _ _) (D.disjoint_inIn_nonIn U w) (by omega) (by omega) cb

private theorem inside {z w x : V} (hz : z ∈ H) (hw : w ∈ L)
    (hx : x ∈ L) (nx : ¬ D.Adj x z) {S : Finset V} (sw : w ∈ S)
    (s3 : S.card = 3)
    (sat : ∀ Y ⊆ H, z ∈ Y → D.NoIndepIn Y 3 → Y.card = 8 → 2 ≤ (S ∩ Y).card) :
    ∀ a ∈ S, a ≠ w → ¬ D.Adj x a := by
  have small := P.cap hz
  have big := (P.exact2 hx).2
  obtain ⟨y,hy⟩ := card_pos.mp
    (show 0 < (D.nonIn L x \ D.nbIn L z).card by
      have := le_card_sdiff (D.nbIn L z) (D.nonIn L x)
      unfold degIn at small
      omega)
  obtain ⟨hy',ny⟩ := mem_sdiff.mp hy
  let Y := H \ (D.nbIn H x ∪ D.nbIn H y)
  have zy : z ∈ Y := by
    refine mem_sdiff.mpr ⟨hz,fun h => ?_⟩
    rcases mem_union.mp h with h | h
    · exact nx ((D.adj_comm _ _).mp (mem_nbIn.mp h).2)
    · exact ny (mem_nbIn.mpr ⟨(mem_nonIn.mp hy').1,(D.adj_comm _ _).mp (mem_nbIn.mp h).2⟩)
  obtain ⟨_,no,cy⟩ := P.common hx hy'
  have k := sat Y sdiff_subset zy no cy
  have nw : w ∉ Y := by
    intro hyw
    have wh := (mem_sdiff.mp hyw).1
    rw [P.eqH] at wh
    exact (mem_sdiff.mp wh).2 hw
  have eq : S ∩ Y = S.erase w := by
    refine eq_of_subset_of_card_le ?_ ?_
    · exact fun a ha => mem_erase.mpr ⟨fun h => nw (h ▸ (mem_inter.mp ha).2),(mem_inter.mp ha).1⟩
    · rw [card_erase_of_mem sw,s3]
      exact k
  intro a ha aw h
  have ay := (mem_inter.mp (show a ∈ S ∩ Y by rw [eq]; exact mem_erase.mpr ⟨aw,ha⟩)).2
  obtain ⟨ah,an⟩ := mem_sdiff.mp ay
  exact an (mem_union_left _ (mem_nbIn.mpr ⟨ah,(D.adj_comm _ _).mp h⟩))

private theorem side {z w y : V} (hz : z ∈ H) (hw : w ∈ D.nbIn L z)
    (hy : y ∈ D.nbIn L z) (ne : w ≠ y) {S : Finset V}
    (sn : S ⊆ D.nbIn U z) (si : D.IsIndep S) (s3 : S.card = 3)
    (either : w ∈ S ∨ y ∈ S)
    (sat : ∀ Y ⊆ H, z ∈ Y → D.NoIndepIn Y 3 → Y.card = 8 → 2 ≤ (S ∩ Y).card) : False := by
  have aux {w y : V} (hw : w ∈ D.nbIn L z) (hy : y ∈ D.nbIn L z)
      (ne : w ≠ y) (sw : w ∈ S) : False := by
    have es : D.nbIn L z = {w,y} := by
      refine (eq_of_subset_of_card_le (insert_subset hw (singleton_subset_iff.mpr hy)) ?_).symm
      rw [card_pair ne]
      exact P.cap hz
    obtain ⟨wl,_⟩ := mem_nbIn.mp hw
    obtain ⟨yl,yz⟩ := mem_nbIn.mp hy
    have sub : insert z (S.erase w) ⊆ D.nbIn H y := by
      refine insert_subset (mem_nbIn.mpr ⟨hz,(D.adj_comm _ _).mp yz⟩) ?_
      intro a ha
      obtain ⟨aw,as'⟩ := mem_erase.mp ha
      obtain ⟨au,az⟩ := mem_nbIn.mp (sn as')
      have na : ¬ D.Adj a w := fun h => h.elim (si a as' w sw) (si w sw a as')
      have ah : a ∈ H := by
        rw [P.eqH]
        exact mem_sdiff.mpr ⟨au,fun al => na (P.meet hz (mem_nbIn.mpr ⟨al,az⟩) hw aw)⟩
      obtain ⟨x,xl,xa⟩ := P.contact ah
      have xz : D.Adj x z := by
        by_contra nx
        exact P.inside hz wl xl nx sw s3 sat a as' aw xa
      have xx : x ∈ D.nbIn L z := mem_nbIn.mpr ⟨xl,xz⟩
      rw [es,mem_insert,mem_singleton] at xx
      have xy := xx.resolve_left (fun h => na ((D.adj_comm _ _).mp (h ▸ xa)))
      exact mem_nbIn.mpr ⟨ah,(D.adj_comm _ _).mp (xy ▸ xa)⟩
    have nz : z ∉ S.erase w := fun h =>
      D.not_adj_self z (mem_nbIn.mp (sn (mem_of_mem_erase h))).2
    have k := (card_le_card sub).trans (P.two y yl)
    rw [card_insert_of_notMem nz,card_erase_of_mem sw,s3] at k
    omega
  exact either.elim (aux hw hy ne) (aux hy hw ne.symm)

private theorem impossible : False := by
  obtain ⟨z,hz,h2⟩ : ∃ z ∈ H, 1 < D.degIn L z := by
    by_contra! h
    have hh := sum_le_card_nsmul H (D.degIn L) 1 h
    change D.between L H ≤ H.card * 1 at hh
    rw [symm,P.hh] at hh
    unfold between at hh
    rw [sum_congr rfl (show ∀ x ∈ L, D.degIn H x = 2 from fun x hx => (P.exact2 hx).1),
      sum_const,smul_eq_mul,P.hl] at hh
    omega
  obtain ⟨w,hw,y,hy,ne⟩ := one_lt_card.mp h2
  obtain ⟨wl,wz⟩ := mem_nbIn.mp hw
  obtain ⟨yl,yz⟩ := mem_nbIn.mp hy
  have wy := P.meet hz hw hy ne
  have zu := P.sub hz
  obtain ⟨a,b,_,_⟩ := local_bounds P.ht P.hn forces_4_15 zu
  have d := P.dh z hz
  rw [D.degIn_eq] at d
  by_cases k : (D.outIn U z).card = 3
  · have either : w ∈ D.outIn U z ∨ y ∈ D.outIn U z := by
      rcases wz with h | h
      · exact Or.inr (mem_outIn.mpr ⟨P.lu yl,yz.resolve_left
          (fun h' => P.ht (D.hasTT_of_in h h' wy))⟩)
      · exact Or.inl (mem_outIn.mpr ⟨P.lu wl,h⟩)
    refine P.side hz hw hy ne (fun _ hx => mem_nbIn.mpr
      ⟨(mem_outIn.mp hx).1,Or.inr (mem_outIn.mp hx).2⟩) (isIndep_outIn P.ht _ _) k either ?_
    intro Y yh zy no cy
    have sub : D.outIn Y z ⊆ D.outIn U z ∩ Y := fun x hx =>
      mem_inter.mpr ⟨filter_subset_filter _ (yh.trans P.sub) hx,(mem_outIn.mp hx).1⟩
    have deg := degIn_eq_four P.ht no cy zy
    rw [D.degIn_eq] at deg
    obtain ⟨_,i,_,_⟩ := local_bounds P.ht no forces_2_4 zy
    exact le_trans (by omega) (card_le_card sub)
  · have either : w ∈ D.inIn U z ∨ y ∈ D.inIn U z := by
      rcases wz with h | h
      · exact Or.inl (mem_inIn.mpr ⟨P.lu wl,h⟩)
      · exact Or.inr (mem_inIn.mpr ⟨P.lu yl,yz.resolve_right
          (fun h' => P.ht (D.hasTT_of_out h h' wy))⟩)
    refine P.side hz hw hy ne (fun _ hx => mem_nbIn.mpr
      ⟨(mem_inIn.mp hx).1,Or.inl (mem_inIn.mp hx).2⟩) (isIndep_inIn P.ht _ _) (by omega) either ?_
    intro Y yh zy no cy
    have sub : D.inIn Y z ⊆ D.inIn U z ∩ Y := fun x hx =>
      mem_inter.mpr ⟨filter_subset_filter _ (yh.trans P.sub) hx,(mem_inIn.mp hx).1⟩
    have deg := degIn_eq_four P.ht no cy zy
    rw [D.degIn_eq] at deg
    obtain ⟨o,_,_,_⟩ := local_bounds P.ht no forces_2_4 zy
    exact le_trans (by omega) (card_le_card sub)

end Split
private theorem low {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (hu : U.card = 20) (he : D.arcsIn U = 66) (hc : Cortes20 D U)
    (hmin : ∀ x ∈ U, 6 ≤ D.degIn U x) {v : V} (hv : v ∈ U)
    (hd : D.degIn U v = 6) :
    D.degIn (U \ (U.filter fun x => D.degIn U x = 6)) v ≤ 2 ∧
    ∀ x ∈ U, D.Adj x v → D.degIn U x ≤ 7 := by
  obtain ⟨ua,ub⟩ := hc he v hv hd
  let A := D.outIn U v
  let B := D.inIn U v
  let X := D.nonIn U v
  obtain ⟨h1,h2,_,h4⟩ := local_bounds ht hn forces_4_15 hv
  change A.card ≤ 4 at h1
  change B.card ≤ 4 at h2
  change U.card = 1 + A.card + B.card + X.card at h4
  rw [D.degIn_eq] at hd
  change A.card + B.card = 6 at hd
  have hno : D.NoIndepIn X 4 := hn.nonIn hv
  have hden := density13 D X ht hno (by omega)
  change 44 ≤ D.arcsIn X + D.between A X at ua
  change 44 ≤ D.arcsIn X + D.between B X at ub
  obtain ⟨ha,hb⟩ := cost D hv ht
  change D.arcsIn U = D.arcsIn X + A.card + D.between A X + (∑ x ∈ B, D.degIn U x) at ha
  change D.arcsIn U = D.arcsIn X + B.card + D.between B X + (∑ x ∈ A, D.degIn U x) at hb
  have lo (S : Finset V) (hS : S ⊆ U) :
      6*S.card + (S.filter fun x => D.degIn U x ≠ 6).card ≤ ∑ x ∈ S, D.degIn U x := by
    have hh : ∑ x ∈ S, (6 + if D.degIn U x ≠ 6 then 1 else 0) ≤ ∑ x ∈ S, D.degIn U x :=
      Finset.sum_le_sum fun x hx => by have := hmin x (hS hx); split_ifs <;> omega
    rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_comm,
       ← Finset.card_filter] at hh
    exact hh
  have la := lo A (D.outIn_subset U v)
  have lb := lo B (D.inIn_subset U v)
  have cut (S : Finset V) (hS : S ⊆ U) (hi : D.IsIndep S) (hdis : Disjoint S X) :
      (S.card = 4 → 2*X.card ≤ D.between S X + 8) ∧ (S.card = 3 → 2*X.card ≤ D.between S X + 16) := by
    have hn' := hn.mono (Finset.union_subset hS (D.nonIn_subset U v))
    constructor
    · intro h
      have := lemma2 ht hi hdis (by rw [h]; exact hn')
      omega
    · intro h
      have := cut_near D ht hi hdis (by rw [h]; exact hn') (by rw [h]; exact hno)
      omega
  obtain ⟨a4,a3⟩ := cut A (D.outIn_subset U v) (isIndep_outIn ht _ _) (D.disjoint_outIn_nonIn U v)
  obtain ⟨b4,b3⟩ := cut B (D.inIn_subset U v) (isIndep_inIn ht _ _) (D.disjoint_inIn_nonIn U v)
  have hA : A.card = 3 := by omega
  have hB : B.card = 3 := by omega
  constructor
  · have hsub : D.nbIn (U \ (U.filter fun x => D.degIn U x = 6)) v ⊆
        (A.filter fun x => D.degIn U x ≠ 6) ∪ (B.filter fun x => D.degIn U x ≠ 6) := by
      intro x hx
      obtain ⟨hx',hxv⟩ := mem_nbIn.mp hx
      obtain ⟨hxU,hxL⟩ := Finset.mem_sdiff.mp hx'
      have hne : D.degIn U x ≠ 6 := fun h => hxL (Finset.mem_filter.mpr ⟨hxU,h⟩)
      rcases hxv with h | h
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_inIn.mpr ⟨hxU,h⟩,hne⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_outIn.mpr ⟨hxU,h⟩,hne⟩)
    have hhigh := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    change (D.nbIn (U \ (U.filter fun x => D.degIn U x = 6)) v).card ≤ 2
    omega

  · intro x hx h
    have aux (S : Finset V) (hS : S ⊆ U) (hs : S.card = 3) (hxS : x ∈ S)
        (hsum : ∑ y ∈ S, D.degIn U y ≤ 19) : D.degIn U x ≤ 7 := by
      have hh := Finset.card_nsmul_le_sum (S.erase x) (D.degIn U) 6
        (fun y hy => hmin y (hS (Finset.mem_of_mem_erase hy)))
      rw [smul_eq_mul,card_erase_of_mem hxS,hs] at hh
      rw [← Finset.add_sum_erase S (D.degIn U) hxS] at hsum
      change 2 * 6 ≤ ∑ y ∈ S.erase x, D.degIn U y at hh
      omega
    rcases h with h | h
    · exact aux B (D.inIn_subset U v) hB (mem_inIn.mpr ⟨hx,h⟩) (by omega)
    · exact aux A (D.outIn_subset U v) hA (mem_outIn.mpr ⟨hx,h⟩) (by omega)

end Twenty

/-- El único ingrediente adicional para 67 es la cota local
de la suma de los arcos de X y su corte con uno de los lados. -/
theorem extra20_of_cortes (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (hu : U.card = 20) (hc : Cortes20 D U) : 67 ≤ D.arcsIn U := by
  by_contra! h
  have he : D.arcsIn U = 66 := by have := mejora20 D U ht hn hu; omega
  have hmin := Twenty.min6 D ht hn hu he
  have bound (x : V) (hx : x ∈ U) : 5 ≤ D.degIn U x ∧ D.degIn U x ≤ 8 := by
    obtain ⟨h1,h2,h3,h4⟩ := local_bounds ht hn forces_4_15 hx
    rw [D.degIn_eq]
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
  have low (v : V) (hv : v ∈ L) :
      D.degIn H v ≤ 2 ∧ ∀ x ∈ U, D.Adj x v → D.degIn U x ≤ 7 :=
    Twenty.low D ht hn hu he hc hmin (lu hv) (dl v hv)
  have two (v : V) (hv : v ∈ L) : D.degIn H v ≤ 2 := (low v hv).1
  by_cases h8 : L.card = 8
  · have dh (x : V) (hx : x ∈ H) : D.degIn U x = 7 := by
      have n8 : D.degIn U x ≠ 8 := by
        intro h8x
        have hxj : x ∈ J := mem_filter.mpr ⟨hx,h8x⟩
        have := card_pos.mpr (show J.Nonempty from ⟨x,hxj⟩)
        omega
      obtain ⟨xu,xl⟩ := mem_sdiff.mp hx
      have n6 : D.degIn U x ≠ 6 := fun h6 => xl (mem_filter.mpr ⟨xu,h6⟩)
      have := bound x xu
      have := hmin x xu
      omega
    have P : Twenty.Split D U L H := ⟨ht,hn,hu,he,h8,by omega,lu,rfl,dl,dh,two⟩
    exact P.impossible
  by_cases h10 : L.card ≤ 10
  · exact bloc D ht hn L lu (by decide : 3+2=5) forces_3_9 forces_2_4 (by omega)
      (by change 4+3*2 ≤ H.card; omega) two
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := two_lt_card_iff.mp
    (show 2 < J.card by omega)
  have allH (w : V) (hw : w ∈ J) : insert w (D.nbIn U w) = H := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro t h
      rcases mem_insert.mp h with rfl | h
      · exact jh hw
      obtain ⟨tu,tw⟩ := mem_nbIn.mp h
      refine mem_sdiff.mpr ⟨tu,fun tl => ?_⟩
      have h7 := (low t tl).2 w (ju hw) ((D.adj_comm _ _).mp tw)
      have h8 := dj w hw
      omega
    · have hno : w ∉ D.nbIn U w := fun h => D.not_adj_self w (mem_nbIn.mp h).2
      have hw8 : (D.nbIn U w).card = 8 := dj w hw
      rw [card_insert_of_notMem hno,hw8]
      omega
  have pair {w t : V} (hw : w ∈ J) (ht : t ∈ H) (ne : w ≠ t) : D.Adj w t := by
    rw [← allH w hw] at ht
    exact (D.adj_comm _ _).mp
      (mem_nbIn.mp ((mem_insert.mp ht).resolve_left ne.symm)).2
  obtain ⟨t,ht'⟩ := card_pos.mp
    (show 0 < (H \ {x,y,z}).card by
      have hno : x ∉ D.nbIn U x := fun h => D.not_adj_self x (mem_nbIn.mp h).2
      have hc := congrArg Finset.card (allH x hx)
      have hx8 : (D.nbIn U x).card = 8 := dj x hx
      rw [card_insert_of_notMem hno,hx8] at hc
      have h1 := card_insert_le x ({y,z} : Finset V)
      rw [card_pair hyz] at h1
      have h2 := le_card_sdiff ({x,y,z} : Finset V) H
      omega)
  obtain ⟨th,tn⟩ := mem_sdiff.mp ht'
  simp only [mem_insert,mem_singleton,not_or] at tn
  exact ht (D.hasTT_of_four (pair hx (jh hy) hxy) (pair hx (jh hz) hxz)
    (pair hx th (Ne.symm tn.1)) (pair hy (jh hz) hyz) (pair hy th (Ne.symm tn.2.1))
    (pair hz th (Ne.symm tn.2.2)))

end K63.Puro

#print axioms K63.Puro.extra20_of_cortes
